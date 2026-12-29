module

public import CQL.Equilibrium.TiedNecessity
public import CQL.Dynamics.DiagonalStability
import Mathlib.Tactic.Linarith

/-!
# Existence and uniqueness in a fixed neighborhood

The image need only preserve the scaled ball. Contraction itself holds
on the larger inverse image of the entire original ball. This distinction
lets us compare against every SVE there, as required by December B.6.
-/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped NNReal Topology
namespace CQL

variable {S : Type*} [Fintype S]

namespace PositiveDiagonal

variable (d : PositiveDiagonal S) {f : Valuation S → Valuation S} {u : Valuation S} {r e : ℝ}

/-- The fixed point is within twice the center error. Uniqueness extends
to the whole original ball even if the diagonal is poorly conditioned. -/
theorem fixed_point (hr : 0 < r) (he : e < r/4)
    (error : dist (d.scale (f u)) (d.scale u) ≤ e)
    (hl : LipschitzOnWith (1/2 : ℝ≥0) (d.conjugate f) (d.unscale ⁻¹' closedBall u r)) :
    ∃ z, z = f z ∧ dist (d.scale z) (d.scale u) ≤ 2*e ∧
      ∀ y ∈ closedBall u r, y = f y → y = z := by
  let D := closedBall (d.scale u) r
  let G := d.conjugate f
  have lip : LipschitzOnWith (1/2 : ℝ≥0) G D := hl.mono (d.unscale_ball u r)
  have hc : d.scale u ∈ D := mem_closedBall_self hr.le
  have bound (x) (hx : x ∈ D) :
      dist (G x) (d.scale u) ≤ 1/2 * dist x (d.scale u) + e := by
    refine (dist_triangle _ (G (d.scale u)) _).trans (add_le_add (lip.dist_le_mul x hx _ hc) ?_)
    simpa only [G, d.conjugate_scale] using error
  have hm : MapsTo G D D := by
    intro x hx
    apply mem_closedBall.mpr
    exact (bound x hx).trans (by linarith [mem_closedBall.mp hx])
  let F := hm.restrict G D D
  have hL : LipschitzWith (1/2 : ℝ≥0) F := fun x y => lip x.property y.property
  have hF : ContractingWith (1/2 : ℝ≥0) F := ⟨by norm_num, hL⟩
  let : Nonempty D := ⟨⟨d.scale u, hc⟩⟩
  let : CompleteSpace D := isClosed_closedBall.isComplete.completeSpace_coe
  let p := hF.fixedPoint F
  have fix : G p.val = p.val := congrArg Subtype.val hF.fixedPoint_isFixedPt
  have near := bound p.val p.property
  rw [fix] at near
  let z := d.unscale p.val
  have hz : z = f z := by
    apply d.injective
    rw [show d.scale z = p.val from d.scale_unscale _]
    exact fix.symm
  have hin : z ∈ closedBall u r := d.unscale_ball u r p.property
  refine ⟨z, hz, ?_, ?_⟩
  · rw [show d.scale z = p.val from d.scale_unscale _]
    linarith only [near]
  intro y hy hyf
  have h := d.conjugate_distance hl hy hin
  rw [← hyf, ← hz] at h
  change dist (d.scale y) (d.scale z) ≤ (1/2 : ℝ) * dist (d.scale y) (d.scale z) at h
  exact d.injective (dist_le_zero.mp (by linarith only [h]))

end PositiveDiagonal

namespace TiedBounds

variable [DecidableEq S] {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}
  (h : TiedBounds T u a r η C)

include h in
theorem eventual_solution (hc : IsClosestConsistent T u) :
    ∀ᶠ β : Sensitivity in atTop, ∃ z ∈ ball u r,
      IsSVE T β z ∧ (∀ y ∈ ball u r, IsSVE T β y → y = z) ∧
      ‖z-u‖ ≤ 2 * Real.exp (-((β : ℝ)*(η/2))) ∧
      LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) z ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
        (z, propensity T β z) := by
  filter_upwards [h.eventual] with β hh
  obtain ⟨hβ, he, he', hl⟩ := hh
  let d := h.diagonal β
  let e := Real.exp (-((β : ℝ)*(η/2)))
  have err : dist (d.scale (assessment T β u)) (d.scale u) ≤ e := by
    refine (d.scale_dist _ _).trans ((mul_le_mul_of_nonneg_left ?_ d.bound_pos.le).trans he')
    rw [dist_eq_norm]
    have eq : closestAssessment T u = u := (funext hc).symm
    simpa only [eq] using h.center β hβ
  obtain ⟨z, hz, bound, unique⟩ := d.fixed_point h.radius_pos he err hl
  have hp : IsSVE T β z := hz
  have hin : dist (d.scale z) (d.scale u) < r/2 := by linarith only [bound, he]
  have sub : closedBall (d.scale z) (r/2) ⊆ closedBall (d.scale u) r :=
    closedBall_subset_closedBall' (by linarith)
  have lip : LipschitzOnWith (1/2 : ℝ≥0) (d.conjugate (assessment T β))
      (closedBall (d.scale z) (r/2)) := hl.mono (sub.trans (d.unscale_ball u r))
  have hr := half_pos h.radius_pos
  exact ⟨z, mem_ball.mpr ((d.dist_scale _ _).trans_lt (hin.trans (half_lt_self h.radius_pos))),
    hp, fun y hy => unique y (ball_subset_closedBall hy),
    (dist_eq_norm _ _).symm.trans_le ((d.dist_scale _ _).trans bound),
    d.normalized hp hr (by norm_num) lip, d.joint hp hr (by norm_num) lip⟩

end TiedBounds
end CQL
