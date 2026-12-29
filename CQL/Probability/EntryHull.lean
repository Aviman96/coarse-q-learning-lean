module

public import CQL.Probability.SupportedWords
public import CQL.Probability.ObjectiveReward
public import CQL.Core.Assessment
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! December 24, Appendix A.10, lines 2483–2500, physical p. 57,
and the frozen mixture at line 5350, physical p. 96. Supported physical
letters suffice for the mean vector of any feasible frozen profile. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace CQL.Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

def entryBasis (s : S) : Valuation D.ActiveClass :=
  fun i => if s = i.val then 1 else 0

/-- A one-period count and indicated reward on the retained labels. -/
def entryOutcome (s : S) (r : ℝ) : Valuation D.ActiveClass × Valuation D.ActiveClass :=
  (entryBasis D s, r • entryBasis D s)

variable {D R}

def EntryLetter.outcome (l : EntryLetter D R) := entryOutcome D l.label l.value

variable (D R)

/-- Closed convex hull of all physically supported one-period outcomes. -/
def entryHull : Set (Valuation D.ActiveClass × Valuation D.ActiveClass) :=
  closure (convexHull ℝ (range (EntryLetter.outcome (D := D) (R := R))))

theorem convex_entryHull : Convex ℝ (entryHull D R) :=
  (convex_convexHull ℝ _).closure

theorem isClosed_entryHull : IsClosed (entryHull D R) := isClosed_closure

theorem EntryLetter.outcome_mem {D : ObjectiveModel A S} {R : RewardLaws A}
    (l : EntryLetter D R) : l.outcome ∈ entryHull D R :=
  subset_closure (subset_convexHull ℝ _ (mem_range_self l))

/-- Null menus and zero implementation weights contribute the zero measure.
All other terms use points of the corresponding physical reward support. -/
theorem mixture_ae_entry (w : Finset S) (s : S) :
    ∀ᵐ r ∂mixture D R w s, entryOutcome D s r ∈ entryHull D R := by
  unfold mixture
  refine ae_finsetSum_measure_iff.mpr fun p _ => ?_
  by_cases hp : 0 < D.mass p
  · refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun a ha => ?_) _
    by_cases hw : 0 < D.implementation.weight p s a
    · refine Measure.ae_smul_measure ?_ _
      have h : ∀ᵐ r ∂R.law a, r ∈ (R.law a).support := Measure.support_mem_ae
      exact h.mono fun r hr => (⟨p, s, a, r, hp, ha, hw, hr⟩ : EntryLetter D R).outcome_mem
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hw)]
  · simp [le_antisymm (le_of_not_gt hp) (D.mass_nonneg p)]

variable {D R} {M₂ : ℝ}

/-- The mean at each supported class-menu incidence belongs to the hull,
even if the mean itself has zero probability or lies outside the support. -/
theorem RewardMoments.incidence_mem_entryHull (hm : RewardMoments D R M₂)
    (w : Menu D.reducedTree.support) (s : D.ActiveClass) (hs : s ∈ w.val) :
    entryOutcome D s.val (payoff0 D.reducedTree w.val s) ∈ entryHull D R := by
  let μ := mixture D R (D.originalMenu w.val) s.val
  have hw : 0 < rawMenuMass D (D.originalMenu w.val) := by
    unfold rawMenuMass
    rw [← D.fiberMass_eq_original]
    exact D.reducedTree.parameters.mass_pos w
  let : IsProbabilityMeasure μ :=
    mixture_probability D R hw (Finset.mem_map.mpr ⟨s, hs, rfl⟩)
  have hi : Integrable (fun r : ℝ => r) μ := integrable_mixture D R (hm.integrable D R) _ _
  have he : (∫ r, entryOutcome D s.val r ∂μ) =
      entryOutcome D s.val (payoff0 D.reducedTree w.val s) := by
    have hmean : (∫ r, r ∂μ) = payoff0 D.reducedTree w.val s := by
      rw [payoff0_of_mem _ w.property hs]
      exact mixture_incidence_mean D R hm ⟨w, s, hs⟩
    unfold entryOutcome
    rw [integral_pair (integrable_const _) (hi.smul_const _), integral_smul_const,
      integral_const, hmean]
    simp
  rw [← he]
  exact (convex_entryHull D R).integral_mem (isClosed_entryHull D R)
    (mixture_ae_entry D R _ _) ((integrable_const _).prodMk (hi.smul_const _))

theorem profile_mean_eq_sum (D : ObjectiveModel A S) (q : ChoiceProfile D.reducedTree.support) :
    (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) =
      ∑ w : Menu D.reducedTree.support, D.reducedTree.parameters.mass w •
        ∑ s ∈ w.val, q.val w s • entryOutcome D s.val (payoff0 D.reducedTree w.val s) := by
  apply Prod.ext <;> funext i
  · change selectionMass D.reducedTree q i = _
    rw [selectionMass_eq_sum_univ, Prod.fst_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Prod.smul_fst, Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      entryOutcome, entryBasis, Subtype.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hi : i ∈ w.val
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, q.of_notMem w hi, mul_zero]
  · change profileRewardMass D.reducedTree q i = _
    rw [profileRewardMass_eq_sum_univ, Prod.snd_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Prod.smul_snd, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      entryOutcome, entryBasis, Subtype.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hi : i ∈ w.val
    · rw [ite_eq_left hi, mul_assoc]
    · rw [ite_eq_right hi, q.of_notMem w hi, mul_zero, zero_mul]

/-- Every frozen choice profile is admissible, including boundary profiles
with zero probabilities on some available choices. -/
theorem RewardMoments.profile_mem_entryHull (hm : RewardMoments D R M₂)
    (q : ChoiceProfile D.reducedTree.support) :
    (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) ∈ entryHull D R := by
  rw [profile_mean_eq_sum]
  refine (convex_entryHull D R).sum_mem
    (fun w _ => (D.reducedTree.parameters.mass_pos w).le)
    D.reducedTree.parameters.sum_mass fun w _ => ?_
  exact (convex_entryHull D R).sum_mem (fun s _ => q.nonneg w s) (q.sum_row w)
    (fun s hs => hm.incidence_mem_entryHull w s hs)

end CQL.Probability
