module

public import CQL.Equilibrium.TiedSegment
import all CQL.Equilibrium.ClosestPersistence

/-! December 24 B.6, lines 3460–3474. The second iterate contracts the
closed tube in the original norm. This supplies the printed argument
in addition to the diagonal proof of the named statement. -/

@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Topology NNReal
namespace CQL.TiedBounds
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}
  (h : TiedBounds T u a r η C)
  {β : Sensitivity} {A : ℝ}

theorem tube_eq (A : ℝ) (β : Sensitivity) :
    h.tube A β = closedBall u r ∩ ⋂ i ∈ WinningClasses a,
      (fun z : Valuation S => z i) ⁻¹' closedBall (u i) (A * Real.exp (-((β : ℝ)*η))) := by
  ext v
  simp only [tube, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_closedBall,
    Real.dist_eq]

theorem closed_tube (A : ℝ) (β : Sensitivity) : IsClosed (h.tube A β) := by
  rw [h.tube_eq]
  exact isClosed_closedBall.inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_closedBall.preimage (continuous_apply i))

theorem convex_tube (A : ℝ) (β : Sensitivity) : Convex ℝ (h.tube A β) := by
  rw [h.tube_eq]
  exact (convex_closedBall u r).inter (convex_iInter fun i => convex_iInter fun _ =>
    (convex_closedBall (u i) _).linear_preimage (LinearMap.proj i : Valuation S →ₗ[ℝ] ℝ))

theorem eventual_invariant (ha : C ≤ A) (he : IsClosestConsistent T u) :
    ∀ᶠ β : Sensitivity in atTop,
      MapsTo (assessment T β) (h.tube A β) (ball u r ∩ h.tube A β) := by
  have sm := sensitivity_mul_exp_neg h.rate_pos (C * (1+A+r))
  filter_upwards [eventually_ge_atTop (1 : Sensitivity),
    sm.eventually_lt_const h.radius_pos] with β hβ hsmall
  intro v hv
  have eq : closestAssessment T u = u := (funext he).symm
  have bound := h.tube_error (h.const_pos.le.trans ha) hβ hv
  rw [eq] at bound
  have hin := mem_ball.mpr ((dist_eq_norm _ _).trans_lt (bound.trans_lt hsmall))
  refine ⟨hin, ball_subset_closedBall hin, fun i hi => ?_⟩
  exact (h.pin β hβ v hv.1 i hi).trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)

include h in
theorem product_rate :
    Tendsto (fun β : Sensitivity =>
      2 * C^2 * (β : ℝ)^2 * Real.exp (-((β : ℝ)*η))) atTop (𝓝 0) := by
  have hs := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    ((NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const h.rate_pos)
  have he := hs.const_mul (2 * C^2 / η^2)
  rw [mul_zero] at he
  refine he.congr fun β => ?_
  change (2 * C^2 / η^2) * (((β : ℝ)*η)^2 * Real.exp (-((β : ℝ)*η))) =
    2 * C^2 * (β : ℝ)^2 * Real.exp (-((β : ℝ)*η))
  field_simp [h.rate_pos.ne']

theorem second_iterate (ha : C ≤ A) (he : IsClosestConsistent T u) :
    ∀ᶠ β : Sensitivity in atTop, ∃ q : ℝ≥0,
      (q : ℝ) = 2 * C^2 * (β : ℝ)^2 * Real.exp (-((β : ℝ)*η)) ∧ q < 1 ∧
      MapsTo (assessment T β) (h.tube A β) (h.tube A β) ∧
      LipschitzOnWith q (assessment T β ∘ assessment T β) (h.tube A β) := by
  filter_upwards [eventually_ge_atTop (1 : Sensitivity), h.eventual_invariant ha he,
    h.product_rate.eventually_lt_const zero_lt_one] with β hβ hi hsmall
  let g := assessment T β
  let q : ℝ≥0 := ⟨2 * C^2 * (β : ℝ)^2 * Real.exp (-((β : ℝ)*η)), by positivity⟩
  refine ⟨q, rfl, hsmall, fun x hx => (hi hx).2, ?_⟩
  have diff (x) : DifferentiableAt ℝ g x := (hasFDerivAt_assessment T β x).differentiableAt
  refine (h.convex_tube A β).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => (diff (g x)).comp x (diff x)) ?_
  intro x hx
  change ‖fderiv ℝ (g ∘ g) x‖ ≤ (q : ℝ)
  rw [fderiv_comp x (diff (g x)) (diff x)]
  exact h.derivative_product hβ (hi hx).2.1 hx.1

end CQL.TiedBounds
