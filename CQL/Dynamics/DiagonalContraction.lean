module

public import CQL.Dynamics.LocalContractionStability
public import CQL.Equilibrium.ClosestPersistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal changes of valuation coordinates

December 24 B.6, lines 3439–3474. An invertible diagonal change of
coordinates commutes with the time-dependent gains of the actual
harmonic dynamics. It is fixed when the sensitivity is fixed.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal
namespace CQL

structure PositiveDiagonal (S : Type*) where
  factor : S → ℝ
  bound : ℝ
  one_le_bound : 1 ≤ bound
  one_le : ∀ i, 1 ≤ factor i
  le_bound : ∀ i, factor i ≤ bound

namespace PositiveDiagonal

variable {S : Type*} (d : PositiveDiagonal S)

theorem pos (i : S) : 0 < d.factor i := zero_lt_one.trans_le (d.one_le i)

theorem bound_pos : 0 < d.bound := zero_lt_one.trans_le d.one_le_bound

def scale : Valuation S →L[ℝ] Valuation S :=
  ContinuousLinearMap.pi fun i => d.factor i • (ContinuousLinearMap.proj i : Valuation S →L[ℝ] ℝ)

def unscale : Valuation S →L[ℝ] Valuation S :=
  ContinuousLinearMap.pi fun i => (d.factor i)⁻¹ • (ContinuousLinearMap.proj i : Valuation S →L[ℝ] ℝ)

theorem scale_apply (z : Valuation S) (i : S) : d.scale z i = d.factor i * z i := rfl
theorem unscale_apply (z : Valuation S) (i : S) : d.unscale z i = (d.factor i)⁻¹ * z i := rfl

@[simp] theorem scale_unscale (z : Valuation S) : d.scale (d.unscale z) = z := by
  funext i
  rw [scale_apply, unscale_apply, mul_inv_cancel_left₀ (d.pos i).ne']

@[simp] theorem unscale_scale (z : Valuation S) : d.unscale (d.scale z) = z := by
  funext i
  rw [unscale_apply, scale_apply, inv_mul_cancel_left₀ (d.pos i).ne']

theorem injective : Function.Injective d.scale :=
  Function.LeftInverse.injective (show Function.LeftInverse d.unscale d.scale from d.unscale_scale)

variable [Fintype S]

theorem scale_norm (x : Valuation S) : ‖d.scale x‖ ≤ d.bound * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg d.bound_pos.le (norm_nonneg _))).mpr fun i => ?_
  rw [scale_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (d.pos i)]
  exact mul_le_mul (d.le_bound i) (norm_le_pi_norm x i) (norm_nonneg _) d.bound_pos.le

theorem unscale_norm (x : Valuation S) : ‖d.unscale x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [unscale_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (d.pos i))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (d.one_le i))).trans
    (norm_le_pi_norm x i)

theorem scale_dist (x y : Valuation S) : dist (d.scale x) (d.scale y) ≤ d.bound * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact d.scale_norm _

theorem dist_scale (x y : Valuation S) : dist x y ≤ dist (d.scale x) (d.scale y) := by
  simpa only [dist_eq_norm, ← map_sub, unscale_scale] using d.unscale_norm (d.scale (x-y))

def conjugate (f : Valuation S → Valuation S) (z : Valuation S) : Valuation S :=
  d.scale (f (d.unscale z))

omit [Fintype S] in
@[simp] theorem conjugate_scale (f : Valuation S → Valuation S) (x : Valuation S) :
    d.conjugate f (d.scale x) = d.scale (f x) := by rw [conjugate, unscale_scale]

theorem unscale_ball (u : Valuation S) (r : ℝ) :
    closedBall (d.scale u) r ⊆ d.unscale ⁻¹' closedBall u r := by
  intro x hx
  refine mem_closedBall.mpr ((d.dist_scale _ _).trans ?_)
  rw [scale_unscale]
  exact mem_closedBall.mp hx

theorem conjugate_distance {f : Valuation S → Valuation S} {A : Set (Valuation S)}
    {q : ℝ≥0} (hl : LipschitzOnWith q (d.conjugate f) (d.unscale ⁻¹' A))
    {x y : Valuation S} (hx : x ∈ A) (hy : y ∈ A) :
    dist (d.scale (f x)) (d.scale (f y)) ≤ (q : ℝ) * dist (d.scale x) (d.scale y) := by
  simpa only [conjugate_scale] using
    hl.dist_le_mul (d.scale x) (by simpa) (d.scale y) (by simpa)

end PositiveDiagonal

end CQL
