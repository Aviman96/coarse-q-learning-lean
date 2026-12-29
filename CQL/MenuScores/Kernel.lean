module

public import CQL.MenuScores.Physical

/-!
# Disintegration of the score experiment

The experiment is a realization of a kernel on actual observations.
The kernel does not use any of the unobserved potential responses.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.MenuScores
open Probability

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  (T : ReducedTree S) (B : Menu T.support → PhysicalMenu I)

theorem weight_sum (g : PhysicalMenu I → ℝ≥0∞) :
    ∑ p, ENNReal.ofReal (weight T B p) * g p =
    ∑ w, ENNReal.ofReal (T.parameters.mass w) * g (B w) := by
  have hn (p : PhysicalMenu I) (w : Menu T.support) (_ : w ∈ Finset.univ) :
      0 ≤ if B w = p then T.parameters.mass w else 0 := by
    split
    · exact (T.parameters.mass_pos w).le
    · exact le_rfl
  simp only [weight, ENNReal.ofReal_sum_of_nonneg (hn _), Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by simp [apply_ite ENNReal.ofReal,ite_mul]

variable [MeasurableSpace I] (R : RewardLaws I) (β : Sensitivity)

/-- Draw the exogenous menu, logit-randomize over the available indices
and record the response from the chosen row. -/
def scoreStep (v : Valuation I) : Measure (Observation I) :=
  ∑ w, ENNReal.ofReal (T.parameters.mass w) •
    ∑ i ∈ (B w).val, ENNReal.ofReal (logit β v (B w).val i) •
      (R.law i).map (fun r => ((B w).val,i,r))

omit [Fintype I] in
theorem scoreStep_apply (v : Valuation I) {U : Set (Observation I)} (hU : MeasurableSet U) :
    scoreStep T B R β v U =
    ∑ w, ENNReal.ofReal (T.parameters.mass w) *
      ∑ i ∈ (B w).val, ENNReal.ofReal (logit β v (B w).val i) *
        R.law i ((fun r => ((B w).val,i,r)) ⁻¹' U) := by
  have hm (p : PhysicalMenu I) (i : I) : Measurable (fun r : ℝ => (p.val,i,r)) := by fun_prop
  simp only [scoreStep,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (hm _ _) hU]

theorem reduced_eq_scoreStep (f v : Valuation I) :
    reducedStep (experiment T B f) R β v = scoreStep T B R β v := by
  let D := experiment T B f
  ext U hU
  rw [← map_physicalStep_observe, Measure.map_apply (measurable_observe D) hU,
    physicalStep_apply D R β v (measurable_observe D hU),scoreStep_apply _ _ _ _ _ hU,
    ← weight_sum T B (fun p => ∑ i ∈ p.val, ENNReal.ofReal (logit β v p.val i) *
      R.law i ((fun r => (p.val,i,r)) ⁻¹' U))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  let F (i : I) := ∑ a ∈ representatives D.classOf p i,
      ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) i *
        D.implementation.weight p i a) *
      R.law a ((fun r => (p,i,a,r)) ⁻¹' (observe D ⁻¹' U))
  change (∑ i, F i) = _
  rw [← Finset.sum_subset (Finset.subset_univ p.val) (f := F) (by
    intro i _ hi
    have e : representatives D.classOf p i = ∅ := by
      ext a
      simp [representatives,D,experiment]
      exact fun ha h => hi (h ▸ ha)
    simp [F,e])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : representatives D.classOf p i = {i} := by
    ext a
    simp [representatives,D,experiment]
    exact fun h => h.symm ▸ hi
  have hw : D.implementation.weight p i i = 1 := by
    simpa only [e,Finset.sum_singleton] using D.implementation.sum_one p i (by
      change i ∈ p.val.image id
      simpa only [Finset.image_id] using hi)
  unfold F
  rw [e,Finset.sum_singleton,hw,mul_one,ENNReal.ofReal_mul (D.mass_nonneg _),mul_assoc]
  simp only [D,experiment,Set.preimage_preimage,observe,Finset.image_id]

end CQL.MenuScores
