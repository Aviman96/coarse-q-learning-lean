module

public import CQL.Equilibrium.SingletonPriorityChoice

/-! The finite priority assignment implements actual strict valuation equilibria
for all sufficiently low common singleton shifts. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset Filter
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem base_of_singleton_choices (single : ∀ i : S, {i} ∈ T.support.menus) (q : ChoiceProfile T.support)
    (i : S) (total : selectionMass T q i = mass0 T {i}) : baseMean T q i = anchor T i := by
  let row : Menu T.support := ⟨{i},single i⟩
  have one : q.val row i = 1 := by simpa [row] using q.sum_row row
  have same : T.parameters.mass row = mass0 T {i} := (mass0_of_mem T (single i)).symm
  let m := fun ω : Menu T.support => T.parameters.mass ω*q.val ω i
  have mr : m row = mass0 T {i} := by simp [m,one,same]
  have z (ω : Menu T.support) (hne : ω ≠ row) : m ω = 0 := by
    have le := sum_le_sum_of_subset_of_nonneg (f := m) (subset_univ ({row,ω} : Finset _))
      (fun ν _ _ => mul_nonneg (T.parameters.mass_pos ν).le (q.nonneg ν i))
    rw [sum_pair hne.symm,mr] at le
    change mass0 T {i}+m ω ≤ ∑ ν, T.parameters.mass ν*q.val ν i at le
    rw [← selectionMass_eq_sum_univ,total] at le
    exact le_antisymm (by linarith) (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω i))
  have reward : profileRewardMass T q i = mass0 T {i} * anchor T i := by
    rw [profileRewardMass_eq_sum_univ]
    change ∑ ω, m ω * payoff0 T ω.val i = _
    rw [sum_eq_single row,mr]
    · rfl
    · intro ω _ hne
      rw [z ω hne,zero_mul]
    · simp
  rw [baseMean,reward,total]
  field_simp [((mass0_pos_iff T _).2 (single i)).ne']

theorem priority_implements (single : ∀ i : S, {i} ∈ T.support.menus)
    (reserved : S → Prop) (f : S → ℕ) (h : PriorityOrder T univ reserved f) :
    let a := scoreSelector T.support f
    ∀ᶠ z : ℝ in atBot, IsStrictVE (shift T z) (selectorValues T a z) ∧
      (∀ i j, f i < f j → selectorValues T a z i < selectorValues T a z j) ∧
      ∀ b, reserved b → ∀ i, i ≠ b → selectorValues T a z b < selectorValues T a z i := by
  let a := scoreSelector T.support f
  let q := pureProfile a
  have inj : Function.Injective f := fun _ _ he => h.1 (mem_univ _) (mem_univ _) he
  have mass (i : S) : selectionMass T q i = wonMass T univ f i := physical_win_mass T f inj i
  have shifts (i j : S) : ∀ᶠ z : ℝ in atBot, f i < f j → selectorValues T a z i < selectorValues T a z j := by
    by_cases ordered : f i < f j
    · obtain lt | ⟨onlyJ,onlyI,pay⟩ := h.2.2 i (mem_univ _) j (mem_univ _) ordered
      · have positive : 0 < singletonShare T q i - singletonShare T q j := by
          apply sub_pos.mpr
          simpa only [singletonShare,mass] using lt
        filter_upwards [eventually_lt_atBot ((baseMean T q j - baseMean T q i)/(singletonShare T q i - singletonShare T q j))] with z hz
        intro _
        have prod := (lt_div_iff₀ positive).1 hz
        change baseMean T q i + singletonShare T q i*z < baseMean T q j + singletonShare T q j*z
        linarith only [prod]
      · have mI := (mass i).trans onlyI
        have mJ := (mass j).trans onlyJ
        exact .of_forall fun z _ => by
          change baseMean T q i + (mass0 T {i}/selectionMass T q i)*z <
            baseMean T q j + (mass0 T {j}/selectionMass T q j)*z
          rw [base_of_singleton_choices T single q i mI,base_of_singleton_choices T single q j mJ,mI,mJ,
            div_self ((mass0_pos_iff T _).2 (single i)).ne',div_self ((mass0_pos_iff T _).2 (single j)).ne']
          linarith only [pay]
    · exact .of_forall fun _ impossible => (ordered impossible).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (shifts i)] with z hz
  have selector : IsStrictSelector T.support (selectorValues T a z) a := by
    intro ω i hi hne
    exact hz _ _ (lt_of_le_of_ne (scoreSelector_max _ _ _ _ hi) (fun he => hne (inj he)))
  have distinct : Function.Injective (selectorValues T a z) := by
    intro i j he
    rcases lt_trichotomy (f i) (f j) with lt|eq|gt
    · exact ((hz _ _ lt).ne he).elim
    · exact inj eq
    · exact ((hz _ _ gt).ne he.symm).elim
  exact ⟨⟨a,selector,⟨(selector.greedy_iff q).2 rfl,selectorValues_balance T single a z⟩,distinct.injOn⟩,
    hz,fun b hb i hne => hz _ _ ((h.2.1 b (mem_univ _) hb).2 i (mem_univ _) hne)⟩

/-- D.9's first conclusion for every tree satisfying the source generic conditions. -/
theorem priority_separated_exists (single : ∀ i : S, {i} ∈ T.support.menus) (sep : ResidualSeparated T) :
    ∃ B : ℝ, ∀ z < B, ∃ u : Valuation S, IsStrictVE (shift T z) u := by
  obtain ⟨f,h⟩ := priority_assignment T single _ (generic_pivot T single sep) univ
  obtain ⟨B,hB⟩ := eventually_atBot.1 (priority_implements T single _ f h)
  exact ⟨B,fun z hz => ⟨_,(hB z hz.le).1⟩⟩

/-- D.9.p2. A single shift cutoff works for every designated bottom class,
with the assignment and equilibrium allowed to depend on that class. -/
theorem priority_binary_exists (single : ∀ i : S, {i} ∈ T.support.menus)
    (binary : ∀ i j : S, i ≠ j → {i,j} ∈ T.support.menus) :
    ∃ B : ℝ, ∀ z < B, ∀ b : S, ∃ u : Valuation S, IsStrictVE (shift T z) u ∧ ∀ i, i ≠ b → u b < u i := by
  have each (b : S) : ∀ᶠ z : ℝ in atBot, ∃ u : Valuation S, IsStrictVE (shift T z) u ∧ ∀ i, i ≠ b → u b < u i := by
    obtain ⟨f,h⟩ := priority_assignment T single _ (binary_pivot T single binary b) univ
    filter_upwards [priority_implements T single _ f h] with z hz
    exact ⟨_,hz.1,hz.2.2 b rfl⟩
  obtain ⟨B,hB⟩ := eventually_atBot.1 (eventually_all.mpr each)
  exact ⟨B,fun z hz => hB z hz.le⟩

end CQL.HighSingleton
