module

public import CQL.Core.HarmonicIdentities
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multiplying a scalar normal prior by a normal likelihood

The square completion adapts the retained X15 scalar probe at
`Audit/M00/registry-reviews/ConjugacyEntropy.Scalar.lean`, base
7ba6d9dbcc13874f78e8e0b064668b356210cd8d. Here the new mean is expressed
directly as the harmonic update. Variance parameters are never standard
deviations.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CQL.NormalLearning

theorem square_completion (k m r x : ℝ) (hk : 0 < k) :
    k * (x - m)^2 + (r - x)^2 =
      (k + 1) * (x - (m + 1/(k+1)*(r-m)))^2 + k/(k+1)*(r-m)^2 := by
  have hn := (add_pos hk one_pos).ne'
  field_simp [hn]
  ring

theorem scale (m x : ℝ) {v k : ℝ≥0} (hv : 0 < v) (hk : 0 < k) :
    gaussianPDFReal m (v/k) x = gaussianPDFReal m (v/k) m *
      Real.exp (-(k : ℝ) * (x-m)^2 / (2 * (v : ℝ))) := by
  have hv' : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have hk' : (k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hk).ne'
  simp only [gaussianPDFReal,sub_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,
    Real.exp_zero,mul_one,NNReal.coe_div]
  congr 2
  field_simp

/-- Proportionality is pointwise in the unknown parameter for each real observation. -/
theorem one_step {v k : ℝ≥0} (hv : 0 < v) (hk : 0 < k) (m r : ℝ) :
    let b := m + 1 / ((k : ℝ) + 1) * (r - m)
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, gaussianPDFReal m (v/k) x * gaussianPDFReal x v r =
      c * gaussianPDFReal b (v/(k+1)) x := by
  intro b
  let a := gaussianPDFReal m (v/k) m
  let d := gaussianPDFReal r v r
  let e := gaussianPDFReal b (v/(k+1)) b
  let z := -((k : ℝ) / ((k : ℝ) + 1) * (r - m)^2) / (2 * (v : ℝ))
  have hl : 0 < k + 1 := add_pos hk one_pos
  have ha : 0 < a := gaussianPDFReal_pos _ _ _ (div_pos hv hk).ne'
  have hd : 0 < d := gaussianPDFReal_pos _ _ _ hv.ne'
  have he : 0 < e := gaussianPDFReal_pos _ _ _ (div_pos hv hl).ne'
  refine ⟨a * d * Real.exp z / e,div_pos (mul_pos (mul_pos ha hd) (Real.exp_pos _)) he,?_⟩
  intro x
  have hs : gaussianPDFReal x v r = d * Real.exp (-(r-x)^2 / (2 * (v : ℝ))) := by
    simp [d,gaussianPDFReal]
  have hsum : -(k : ℝ) * (x-m)^2 / (2 * (v : ℝ)) + -(r-x)^2 / (2 * (v : ℝ)) =
      z + -((k : ℝ)+1) * (x-b)^2 / (2 * (v : ℝ)) := by
    rw [neg_mul,← add_div,← neg_add, square_completion _ _ _ _ (NNReal.coe_pos.mpr hk)]
    dsimp only [b,z]
    ring
  rw [scale m x hv hk,hs,scale b x hv hl,NNReal.coe_add,NNReal.coe_one]
  change a * _ * (d * _) = _ * (e * _)
  rw [mul_mul_mul_comm a _ d,← Real.exp_add,hsum,Real.exp_add,
    ← mul_assoc (_ / e) e _,div_mul_cancel₀ _ he.ne']
  ring

end CQL.NormalLearning
