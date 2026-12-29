module

public import CQL.TransverseEscape.Euler

/-!
# Uniform expansion near the equilibrium

December 24, Appendix A, lines 2592–2600.
Continuity of the coefficient at the equilibrium and the adapted inner
product give a common neighborhood for every nonnegative step size.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {d : ℝ} {B : U →L[ℝ] U}
    {E : Type*} [NormedAddCommGroup E]
    {A : E → U →L[ℝ] U} {p : E}

theorem expand_near (hd : 0 < d) (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (ha : ContinuousAt A p) (h0 : A p = B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 p, ∀ h : ℝ, 0 ≤ h → ∀ x,
      (1+d*h)*‖x‖ ≤ ‖euler h (A w) x‖ ∧ ‖euler h (A w) x‖ ≤ (1+C*h)*‖x‖ := by
  refine ⟨‖B‖ + d, by positivity, ?_⟩
  have ht := ha.eventually (Metric.ball_mem_nhds (A p) hd)
  rw [h0] at ht
  filter_upwards [ht] with w hw h hh x
  have hf : ‖A w - B‖ ≤ d := (dist_eq_norm (A w) B ▸ Metric.mem_ball.mp hw : ‖A w - B‖ < d).le
  have he (y : U) : ‖(A w - B) y‖ ≤ d * ‖y‖ :=
    ((A w - B).le_opNorm y).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg y))
  constructor
  · apply lower hh
    intro y
    have hu := (real_inner_le_norm y ((B - A w) y)).trans
      (mul_le_mul_of_nonneg_left (show ‖(B - A w) y‖ ≤ d * ‖y‖ by
        rw [← neg_sub, neg_apply, norm_neg]
        exact he y) (norm_nonneg _))
    rw [sub_apply, inner_sub_right] at hu
    linarith only [hu, hb y, mul_nonneg hd.le (sq_nonneg ‖y‖)]
  · have hs : ‖A w‖ ≤ ‖B‖+d := by
      have h' := norm_sub_norm_le (A w) B
      linarith
    have hu := (A w).le_opNorm x
    rw [euler_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hh]
    have hx := hu.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left hx hh]

end CQL.TransverseEscape
