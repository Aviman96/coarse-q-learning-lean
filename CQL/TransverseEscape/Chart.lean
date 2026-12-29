module

public import CQL.TransverseEscape.Move
public import CQL.TransverseEscape.Perturb

/-!
# Estimates on one neighborhood of the equilibrium

December 24, Appendix A, lines 2590–2604 and 2616–2625.
The drift equation, expansion and local bounds hold on a common open
ball. The transverse derivative estimates remain valid globally when
the ball is shrunk for the conditional variation estimate.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data used before stopping. The derivative estimates are global so that
the Taylor bound applies also to a jump out of the neighborhood. -/
structure Chart (F : E → E) (p : E) (Y : E → U) (A : E → U →L[ℝ] U)
    (d K r : ℝ) : Prop where
  rate : 0 < d
  bound : 0 < K
  radius : 0 < r
  smooth : Bound Y K K
  center : Y p = 0
  continuous : Continuous A
  local_data : ∀ x, dist x p < r →
    ‖F x‖ ≤ K ∧ ‖Y x‖ ≤ K ∧ fderiv ℝ Y x (F x) = A x (Y x) ∧
    ∀ h : ℝ, 0 ≤ h → ∀ u,
      (1+d*h)*‖u‖ ≤ ‖euler h (A x) u‖ ∧ ‖euler h (A x) u‖ ≤ (1+K*h)*‖u‖

variable {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U}
    {d K r : ℝ}

theorem Chart.shrink_radius (h : Chart F p Y A d K r) {s : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    Chart F p Y A d K s :=
  ⟨h.rate, h.bound, hs, h.smooth, h.center, h.continuous,
    fun x hx => h.local_data x (lt_of_lt_of_le hx hr)⟩

/-- The vector field is tangent to the zero set of the transverse coordinate. -/
theorem Chart.invariance (h : Chart F p Y A d K r) {x : E} (hx : dist x p < r)
    (hy : Y x = 0) : fderiv ℝ Y x (F x) = 0 := by
  rw [(h.local_data x hx).2.2.1, hy, map_zero]

theorem chart_exists {L M : ℝ} (hd : 0 < d) (hf : ContinuousAt F p) (h0 : F p = 0)
    (hy : Bound Y L M) (he : Y p = 0) (ha : Continuous A)
    (hj : ∀ᶠ x in 𝓝 p, fderiv ℝ Y x (F x) = A x (Y x))
    (hk : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ h : ℝ, 0 ≤ h → ∀ u,
      (1+d*h)*‖u‖ ≤ ‖euler h (A x) u‖ ∧ ‖euler h (A x) u‖ ≤ (1+C*h)*‖u‖) :
    ∃ K r, Chart F p Y A d K r := by
  obtain ⟨C, hc, h⟩ := hk
  let K := max (max L M) C
  have hc' : C ≤ K := le_max_right _ _
  have hp := hc.trans_le hc'
  have hu := hf.norm.eventually (gt_mem_nhds (show ‖F p‖ < K by simpa [h0] using hp))
  have hv := (hy.diff.continuous.continuousAt (x := p)).norm.eventually
    (gt_mem_nhds (show ‖Y p‖ < K by simpa [he] using hp))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hu.and (hv.and (hj.and h)))
  refine ⟨K, r, hd, hp, hr, hy.mono ((le_max_left L M).trans (le_max_left _ _))
    ((le_max_right L M).trans (le_max_left _ _)), he, ha, ?_⟩
  intro x hx
  obtain ⟨hu', hv', hj', h'⟩ := hb (Metric.mem_ball.mpr hx)
  refine ⟨le_of_lt hu', le_of_lt hv', hj', fun t ht u => ⟨(h' t ht u).1, ?_⟩⟩
  exact (h' t ht u).2.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right hc' ht) _) (norm_nonneg _))

end CQL.TransverseEscape
