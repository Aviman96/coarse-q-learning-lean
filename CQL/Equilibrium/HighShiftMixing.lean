module

public import CQL.Equilibrium.HighSingletonComparison
public import CQL.Welfare.EfficientGraph
import all CQL.Equilibrium.HighSingletonTies
import Mathlib.Tactic.Linarith

/-!
# The December mixing cutoff and the lowest-valued menu

December 24, Main Theorem 5(ii) and D.4, lines 4288–4373. The old
tie cutoff and the new welfare cutoff need not be ordered. The private
singleton identity from the old ties argument is used without its threshold.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Total exogenous probability of singleton menus, denoted Q in D.4. -/
def singletonProbability : ℝ := ∑ s, mass0 T {s}

/-- The menu-wise maximum uses the original, unshifted payoffs. -/
def mixingCutoff : ℝ := (menuWelfare T - leastAnchor T) / (1 - singletonProbability T)

/-- The single December threshold, before choosing a shift or sensitivity. -/
def highShiftCutoff (h : Assumptions T) : ℝ :=
  max 0 (max (covarianceCutoff T h) (mixingCutoff T))

theorem singletonProbability_range (h : Assumptions T) :
    0 < singletonProbability T ∧ singletonProbability T < 1 := by
  classical
  refine ⟨sum_pos (fun s _ => (mass0_pos_iff T _).mpr (h.singleton s)) (classes_nonempty T), ?_⟩
  let F : Finset (Menu T.support) := univ.image (singletonRow T h)
  have hi : Function.Injective (singletonRow T h) := by
    intro i j he
    simpa [singletonRow] using congrArg Subtype.val he
  have hf : ∑ ω ∈ F, T.parameters.mass ω = singletonProbability T := by
    unfold F
    rw [sum_image hi.injOn]
    exact sum_congr rfl fun s _ => (mass0_of_mem T (h.singleton s)).symm
  obtain ⟨ω, hω⟩ := competitiveRows_nonempty T h
  have hout : ω ∉ F := by
    rintro hωF
    obtain ⟨s, _, rfl⟩ := mem_image.mp hωF
    simp [competitiveRows, singletonRow] at hω
  have hle := sum_le_sum_of_subset_of_nonneg (f := T.parameters.mass)
    (subset_univ (insert ω F)) (fun ν _ _ => (T.parameters.mass_pos ν).le)
  rw [sum_insert hout, hf, T.parameters.sum_mass] at hle
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (T.parameters.mass_pos ω)) hle

theorem covarianceCutoff_le_highShiftCutoff (h : Assumptions T) :
    covarianceCutoff T h ≤ highShiftCutoff T h :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem mixingCutoff_le_highShiftCutoff (h : Assumptions T) :
    mixingCutoff T ≤ highShiftCutoff T h :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Weighting the shifted VE equations by their actual selection masses gives
the level bound in D.4 for any globally minimal class. -/
theorem minimum_le_shifted_menuWelfare {z : ℝ} {v : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE (shift T z) v q) {i : S} (hi : ∀ s, v i ≤ v s) :
    v i ≤ menuWelfare T + singletonProbability T * z := by
  calc
    v i = ∑ s, v i * selectionMass T q s := by rw [← mul_sum, sum_selectionMass, mul_one]
    _ ≤ ∑ s, v s * selectionMass T q s :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hi s) (selectionMass_nonneg T q s)
    _ = welfare (shift T z) q := by
      rw [welfare_eq_sum_profileRewardMass]
      exact sum_congr rfl fun s _ => hv.2 s
    _ = welfare T q + singletonProbability T * z := by
      rw [welfare_singletonShift T (fun _ => z) q, singletonShiftValue, singletonProbability, sum_mul]
    _ ≤ _ := add_le_add_left (welfare_le_menuWelfare T q) _

/-- Each minimal class sells with positive probability on a competitive row.
No requirement is imposed on the uniqueness of the global minimizer. -/
theorem minimum_competitive (h : Assumptions T) {z : ℝ} (hz : mixingCutoff T < z)
    {v : Valuation S} {q : ChoiceProfile T.support} (hv : IsVE (shift T z) v q)
    {i : S} (hi : ∀ s, v i ≤ v s) :
    ∃ ω : Menu T.support, ω ∈ competitive T i ∧ 0 < q.val ω i := by
  by_contra! hno
  have alone (ω : Menu T.support) (hne : ω.val ≠ {i}) : q.val ω i = 0 := by
    by_cases him : i ∈ ω.val
    · exact le_antisymm (hno ω (competitive_of_ne_singleton T him hne)) (q.nonneg ω i)
    · exact q.of_notMem ω him
  have he := alone_value T h hv i alone
  have hlt := (div_lt_iff₀ (sub_pos.mpr (singletonProbability_range T h).2)).mp hz
  linarith only [he, hlt, leastAnchor_le T i, minimum_le_shifted_menuWelfare T hv hi]

/-- Every member of a single competitive menu attains the global minimum and
receives a positive probability in the limiting profile. Frequent minimizers
avoid fixing a global ordering at a finite sensitivity. -/
theorem minimum_menu_of_limit (h : Assumptions T) {z : ℝ} (hz : mixingCutoff T < z)
    {v : Valuation S} {q : ChoiceProfile T.support} (hv : IsVE (shift T z) v q)
    {path : Sensitivity → Valuation S}
    (hpath : Tendsto path atTop (𝓝 v))
    (hprof : Tendsto (fun β => logitProfile T.support β (path β)) atTop (𝓝 q)) :
    ∃ ω : Menu T.support, 2 ≤ ω.val.card ∧
      ∀ s ∈ ω.val, (∀ r, v s ≤ v r) ∧ 0 < q.val ω s := by
  have hall : ∀ᶠ β in atTop, ∃ i, ∀ s, path β i ≤ path β s := by
    refine .of_forall fun β => ?_
    obtain ⟨i, _, he⟩ := univ.exists_min_image (path β) (classes_nonempty T)
    exact ⟨i, fun s => he s (mem_univ _)⟩
  obtain ⟨i, hi⟩ := frequently_exists.mp hall.frequently
  have hmin (s : S) : v i ≤ v s := by
    by_contra! hlt
    obtain ⟨_, hm, hs⟩ := (hi.and_eventually
      ((tendsto_pi_nhds.mp hpath s).eventually_lt (tendsto_pi_nhds.mp hpath i) hlt)).exists
    exact hs.not_ge (hm s)
  obtain ⟨ω, hc, hpos⟩ := minimum_competitive T h hz hv hmin
  obtain ⟨him, hcard⟩ := (mem_competitive T).mp hc
  have hlim (s : S) : Tendsto (fun β => logit β (path β) ω.val s) atTop (𝓝 (q.val ω s)) :=
    ((continuous_choiceProfile_entry ω s).tendsto q).comp hprof
  refine ⟨ω, hcard, fun s hs => ⟨fun r => ((hv.1 ω i hpos).2 s hs).trans (hmin r), ?_⟩⟩
  apply hpos.trans_le
  by_contra! hlt
  obtain ⟨β, hm, hrev⟩ := (hi.and_eventually ((hlim s).eventually_lt (hlim i) hlt)).exists
  rw [logit_of_mem _ _ hs, logit_of_mem _ _ him] at hrev
  exact hrev.not_ge (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm s) β.property))
    (denom_pos β (path β) ⟨i, him⟩).le)

end CQL.HighSingleton
