module

public import CQL.Equilibrium.SingletonFrozen

/-! Residual menu assignments for Appendix D.9. A menu remains unassigned
exactly when all of its labels belong to the remaining set. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def remainingRows (R : Finset S) (i : S) := (menusFor T.support i).filter fun ω => ω.val ⊆ R
def remainingMass (R : Finset S) (i : S) : ℝ := ∑ ω ∈ remainingRows T R i, T.parameters.mass ω
def remainingShare (R : Finset S) (i : S) : ℝ := mass0 T {i}/remainingMass T R i

def wonRows (R : Finset S) (f : S → ℕ) (i : S) :=
  (remainingRows T R i).filter fun ω => ∀ j ∈ ω.val, f j ≤ f i
def wonMass (R : Finset S) (f : S → ℕ) (i : S) : ℝ := ∑ ω ∈ wonRows T R f i, T.parameters.mass ω

theorem mem_remaining {R : Finset S} {i : S} {ω : Menu T.support} :
    ω ∈ remainingRows T R i ↔ i ∈ ω.val ∧ ω.val ⊆ R := by simp [remainingRows]

theorem mem_won {R : Finset S} {f : S → ℕ} {i : S} {ω : Menu T.support} :
    ω ∈ wonRows T R f i ↔ i ∈ ω.val ∧ ω.val ⊆ R ∧ ∀ j ∈ ω.val, f j ≤ f i := by
  simp [wonRows,mem_remaining,and_assoc]

theorem won_le_remaining (R : Finset S) (f : S → ℕ) (i : S) : wonMass T R f i ≤ remainingMass T R i :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => (T.parameters.mass_pos ω).le

theorem singleton_le_won (single : ∀ i : S, {i} ∈ T.support.menus) {R : Finset S} (f : S → ℕ) {i : S} (hi : i ∈ R) :
    mass0 T {i} ≤ wonMass T R f i := by
  let row : Menu T.support := ⟨{i},single i⟩
  have inSet : row ∈ wonRows T R f i := (mem_won T).2 ⟨mem_singleton_self _,singleton_subset_iff.mpr hi,
    fun j hj => (mem_singleton.mp hj) ▸ le_rfl⟩
  rw [mass0_of_mem T (single i)]
  exact single_le_sum (f := T.parameters.mass) (fun ω _ => (T.parameters.mass_pos ω).le) inSet

theorem singleton_le_remaining (single : ∀ i : S, {i} ∈ T.support.menus) {R : Finset S} {i : S} (hi : i ∈ R) :
    mass0 T {i} ≤ remainingMass T R i :=
  (singleton_le_won T single (fun _ => 0) hi).trans (won_le_remaining T R _ i)

theorem remaining_positive (single : ∀ i : S, {i} ∈ T.support.menus) {R : Finset S} {i : S} (hi : i ∈ R) :
    0 < remainingMass T R i := ((mass0_pos_iff T _).2 (single i)).trans_le (singleton_le_remaining T single hi)

theorem remaining_mono {R R' : Finset S} (sub : R' ⊆ R) (i : S) : remainingMass T R' i ≤ remainingMass T R i := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => (T.parameters.mass_pos ω).le)
  intro ω hω
  exact (mem_remaining T).2 ⟨((mem_remaining T).1 hω).1,((mem_remaining T).1 hω).2.trans sub⟩

/-- Removing a reserved binary row strictly decreases the other label's residual denominator. -/
theorem remaining_erase_lt {R : Finset S} {i j : S} (hi : i ∈ R) (hj : j ∈ R)
    (bin : {i,j} ∈ T.support.menus) : remainingMass T (R.erase i) j < remainingMass T R j := by
  let row : Menu T.support := ⟨{i,j},bin⟩
  let A := remainingRows T (R.erase i) j
  have hw : row ∈ remainingRows T R j := (mem_remaining T).2 ⟨mem_insert_of_mem (mem_singleton_self j),by
    intro k hk; rcases mem_insert.mp hk with h | h
    · simpa only [h] using hi
    · simpa only [mem_singleton.mp h] using hj⟩
  have hn : row ∉ A := by
    intro he
    exact (notMem_erase i R) (((mem_remaining T).1 he).2 (mem_insert_self _ _))
  have sub : insert row A ⊆ remainingRows T R j := by
    apply insert_subset hw
    intro ω hω
    exact (mem_remaining T).2 ⟨((mem_remaining T).1 hω).1,((mem_remaining T).1 hω).2.trans (erase_subset _ _)⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := T.parameters.mass) sub (fun ω _ _ => (T.parameters.mass_pos ω).le)
  rw [sum_insert hn] at bound
  exact (lt_add_of_pos_left _ (T.parameters.mass_pos row)).trans_le bound

def scoreSelector (H : MenuSupport S) (f : S → ℕ) : Selector H := fun ω =>
  let h := ω.val.exists_max_image f (H.menu_ne _ ω.property)
  ⟨h.choose,h.choose_spec.1⟩

theorem scoreSelector_max (H : MenuSupport S) (f : S → ℕ) (ω : Menu H) (i : S) (hi : i ∈ ω.val) :
    f i ≤ f (scoreSelector H f ω).val := (ω.val.exists_max_image f (H.menu_ne _ ω.property)).choose_spec.2 i hi

theorem physical_win_mass (f : S → ℕ) (inj : Function.Injective f) (i : S) :
    selectionMass T (pureProfile (scoreSelector T.support f)) i = wonMass T univ f i := by
  let a := scoreSelector T.support f
  have rows : wonRows T univ f i = univ.filter (fun ω : Menu T.support => i = (a ω).val) := by
    ext ω
    simp only [mem_won,mem_filter,mem_univ,true_and,subset_univ]
    constructor
    · rintro ⟨hi,maxi⟩
      exact inj (le_antisymm (scoreSelector_max _ _ _ _ hi) (maxi _ (a ω).property))
    · rintro rfl
      exact ⟨(a ω).property,scoreSelector_max _ _ _⟩
  rw [selectionMass_eq_sum_univ,wonMass,rows,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases he : i = (a ω).val <;> simp [← show a = scoreSelector T.support f from rfl,he]

/-- At the last available label the only remaining row is its singleton menu. -/
theorem remaining_last (single : ∀ i : S, {i} ∈ T.support.menus) (i : S) :
    remainingMass T {i} i = mass0 T {i} := by
  let row : Menu T.support := ⟨{i},single i⟩
  have eq : remainingRows T {i} i = {row} := by
    ext ω
    rw [mem_remaining,mem_singleton]
    constructor
    · rintro ⟨hi,hsub⟩
      exact Subtype.ext (hsub.antisymm (singleton_subset_iff.mpr hi))
    · rintro rfl
      exact ⟨mem_singleton_self _,Subset.rfl⟩
  rw [remainingMass,eq,sum_singleton,mass0_of_mem T (single i)]

end CQL.HighSingleton
