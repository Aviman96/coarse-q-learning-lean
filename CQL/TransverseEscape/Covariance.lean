module

public import CQL.ExpandingVariation.Application
import Mathlib.Tactic.Ring

/-!
# Continuity of the covariance in the incidence weights

December 24, Appendix A, lines 2555–2570 and 2602–2604. For fixed linear
functionals, expand the centered mixed moment into a polynomial in the
finite vector of weights. The reward law at each incidence is the actual
mixture from `ExpandingVariation.conditional_law`. Its second moment
suffices to justify every integral in the expansion.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Avoidance ExpandingVariation GenericSelection Probability MeasureTheory

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ}

/-- Entry of the covariance of the frozen observation in any pair of
linear coordinates. On probability vectors the center is its true mean. -/
def covarianceEntry (D : ObjectiveModel A S) (R : RewardLaws A)
    (L M : Pair D.ActiveClass →ₗ[ℝ] ℝ)
    (q : Incidence D.reducedTree.support → ℝ) : ℝ :=
  let p := ∑ j, q j • mean D.reducedTree j
  ∑ j, q j * ∫ r, L (outcome j.2.val r - p) * M (outcome j.2.val r - p) ∂law D R j

/-- Only the first two moments at a fixed incidence enter the expression. -/
theorem mixed_entry (hm : RewardMoments D R M₂) (j : Incidence D.reducedTree.support)
    (L M : Pair D.ActiveClass →ₗ[ℝ] ℝ) (p : Pair D.ActiveClass) :
    (∫ r, L (outcome j.2.val r - p) * M (outcome j.2.val r - p) ∂law D R j) =
      (∫ r, L (outcome j.2.val r) * M (outcome j.2.val r) ∂law D R j) -
        L (mean D.reducedTree j) * M p - L p * M (mean D.reducedTree j) + L p * M p := by
  let := probability D R j
  obtain ⟨hl, el, _⟩ := conditional_moments hm j L 0
  obtain ⟨hm', em, _⟩ := conditional_moments hm j M 0
  simp only [sub_zero] at hl hm' el em
  have ha : Integrable (fun r => L (outcome j.2.val r) * M (outcome j.2.val r))
      (law D R j) := hl.integrable_mul hm'
  have hb := (hl.integrable one_le_two).mul_const (M p)
  have hc := (hm'.integrable one_le_two).const_mul (L p)
  have hd := integrable_const (μ := law D R j) (L p * M p)
  have he (r : ℝ) : L (outcome j.2.val r - p) * M (outcome j.2.val r - p) =
      L (outcome j.2.val r) * M (outcome j.2.val r) -
        L (outcome j.2.val r) * M p - L p * M (outcome j.2.val r) + L p * M p := by
    rw [map_sub, map_sub]
    ring
  simp_rw [he]
  rw [integral_add ((ha.sub' hb).sub' hc) hd, integral_sub (ha.sub' hb) hc,
    integral_sub ha hb, integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul, el, em]

theorem continuous_covarianceEntry (hm : RewardMoments D R M₂)
    (L M : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
    Continuous (covarianceEntry D R L M) := by
  let p := fun q : Incidence D.reducedTree.support → ℝ => ∑ j, q j • mean D.reducedTree j
  have hp : Continuous p := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).smul continuous_const
  have hl := L.continuous_of_finiteDimensional.comp hp
  have hm' := M.continuous_of_finiteDimensional.comp hp
  refine continuous_finsetSum _ fun j _ => (continuous_apply j).mul ?_
  simp_rw [mixed_entry hm j L M]
  exact ((continuous_const.sub (continuous_const.mul hm')).sub
    (hl.mul continuous_const)).add (hl.mul hm')

/-- At the target the covariance on each expanding dual direction is
the full variation of the original frozen law. -/
theorem covarianceEntry_stationary {β : Sensitivity} {v : Valuation D.ActiveClass}
    (hv : IsSVE D.reducedTree β v)
    (f : plus (derivative D.reducedTree β v) →ₗ[ℝ] ℝ) :
    let L := f.comp (project (derivative D.reducedTree β v))
    covarianceEntry D R L L (weights D.reducedTree β v) = fullVariation D R β v f := by
  intro L
  unfold covarianceEntry fullVariation
  rw [weighted, equilibrium_prediction hv]
  simp only [sq, L, LinearMap.comp_apply]

end CQL.TransverseEscape
