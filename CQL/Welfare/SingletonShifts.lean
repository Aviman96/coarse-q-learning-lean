module

public import CQL.Welfare.Benchmark
import Mathlib.Tactic.Ring

/-!
# Singleton shifts preserve all policy comparisons

Appendix Lemma F.6, lines 4056–4069 (PDF p. 100).
-/

@[expose] public section

noncomputable section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Class-specific, signed changes only on supported singleton incidences. -/
abbrev singletonShift (T : ReducedTree S) (δ : S → ℝ) : ReducedTree S where
  support := T.support
  parameters := { T.parameters with
    payoff := fun i => T.parameters.payoff i + if i.1.val = {i.2.val} then δ i.2.val else 0 }

def singletonShiftValue (T : ReducedTree S) (δ : S → ℝ) : ℝ := ∑ s, mass0 T {s} * δ s

theorem payoff0_singletonShift (T : ReducedTree S) (δ : S → ℝ) (ω : Menu T.support) (s : S) :
    payoff0 (singletonShift T δ) ω.val s =
      payoff0 T ω.val s + if ω.val = {s} then δ s else 0 := by
  by_cases hs : s ∈ ω.val
  · rw [payoff0_of_mem (singletonShift T δ) ω.property hs, payoff0_of_mem T ω.property hs]
  · have hne : ω.val ≠ {s} := fun he => hs (he ▸ Finset.mem_singleton_self s)
    simp [hs, hne]

theorem profileRewardMass_singletonShift (T : ReducedTree S) (δ : S → ℝ)
    (q : ChoiceProfile T.support) (s : S) :
    profileRewardMass (singletonShift T δ) q s = profileRewardMass T q s + mass0 T {s} * δ s := by
  rw [profileRewardMass_eq_sum_univ, profileRewardMass_eq_sum_univ]
  simp_rw [payoff0_singletonShift, mul_add, Finset.sum_add_distrib]
  congr 1
  by_cases hs : {s} ∈ T.support.menus
  · let row : Menu T.support := ⟨{s}, hs⟩
    have hq : q.val row s = 1 := by simpa [row] using q.sum_row row
    rw [Finset.sum_eq_single row]
    · rw [mass0_of_mem T hs, hq, mul_one]
      simp [row]
    · intro ω _ hne
      have h : ω.val ≠ {s} := fun he => hne (Subtype.ext he)
      simp [h]
    · simp
  · rw [mass0_of_notMem T hs, zero_mul]
    apply Finset.sum_eq_zero
    intro ω _
    have h : ω.val ≠ {s} := fun he => hs (he ▸ ω.property)
    simp [h]

/-- F.6 first part, for every fixed randomized menu-dependent policy. -/
theorem welfare_singletonShift (T : ReducedTree S) (δ : S → ℝ) (q : ChoiceProfile T.support) :
    welfare (singletonShift T δ) q = welfare T q + singletonShiftValue T δ := by
  simp only [welfare_eq_sum_profileRewardMass, profileRewardMass_singletonShift,
    Finset.sum_add_distrib, singletonShiftValue]

/-- F.6, evaluated on exactly the closure of the common-score policies. -/
theorem coarseWelfare_singletonShift (T : ReducedTree S) (δ : S → ℝ) :
    coarseWelfare (singletonShift T δ) = coarseWelfare T + singletonShiftValue T δ := by
  have hg := isGreatest_coarseWelfare T
  have h : IsGreatest (welfare (singletonShift T δ) '' commonScoreClosure T.support)
      (coarseWelfare T + singletonShiftValue T δ) := by
    constructor
    · obtain ⟨q, hq, hv⟩ := hg.1
      exact ⟨q, hq, (welfare_singletonShift T δ q).trans (congrArg (· + singletonShiftValue T δ) hv)⟩
    · rintro z ⟨q, hq, rfl⟩
      rw [welfare_singletonShift]
      exact add_le_add_left (hg.2 (Set.mem_image_of_mem _ hq)) _
  exact h.csSup_eq

/-- A strict total class ranking, with larger indices representing better ranks. -/
abbrev ClassRanking (S : Type*) [Fintype S] := S ≃ Fin (Fintype.card S)

/-- The highest-ranked available class on each supported menu. -/
def rankingSelector (H : MenuSupport S) (rank : ClassRanking S) : Selector H := fun ω =>
  let h := Finset.exists_max_image ω.val rank (H.menu_ne ω.val ω.property)
  ⟨h.choose, h.choose_spec.1⟩

theorem rankingSelector_max (H : MenuSupport S) (rank : ClassRanking S) (ω : Menu H) :
    ∀ s ∈ ω.val, rank s ≤ rank (rankingSelector H rank ω).val :=
  (Finset.exists_max_image ω.val rank (H.menu_ne ω.val ω.property)).choose_spec.2

def IsMaximizingRanking (T : ReducedTree S) (rank : ClassRanking S) : Prop :=
  ∀ r : ClassRanking S, welfare T (pureProfile (rankingSelector T.support r)) ≤
    welfare T (pureProfile (rankingSelector T.support rank))

/-- The full set of maximizing rankings is invariant, including ties. -/
theorem isMaximizingRanking_singletonShift_iff (T : ReducedTree S) (δ : S → ℝ)
    (rank : ClassRanking S) :
    IsMaximizingRanking (singletonShift T δ) rank ↔ IsMaximizingRanking T rank := by
  simp only [IsMaximizingRanking, welfare_singletonShift, add_le_add_iff_right]

/-- F.6 third part. The same policy is evaluated on both trees. -/
theorem gap_singletonShift (T : ReducedTree S) (δ : S → ℝ) (q : ChoiceProfile T.support) :
    coarseWelfare (singletonShift T δ) - welfare (singletonShift T δ) q = coarseWelfare T - welfare T q := by
  rw [coarseWelfare_singletonShift, welfare_singletonShift]
  ring

/-- Attainment of the closure benchmark itself is also preserved for each fixed policy. -/
theorem attains_coarseWelfare_singletonShift_iff (T : ReducedTree S) (δ : S → ℝ)
    (q : ChoiceProfile T.support) :
    welfare (singletonShift T δ) q = coarseWelfare (singletonShift T δ) ↔ welfare T q = coarseWelfare T := by
  simp only [welfare_singletonShift, coarseWelfare_singletonShift, add_left_inj]

end CQL
