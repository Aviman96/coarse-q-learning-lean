module

public import CQL.Equilibrium.TiedProduct
public import CQL.Equilibrium.ClosestPersistence
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! December 24 B.6, lines 3443–3460. A segment estimate on the
original fixed ball, and the shrinking tube of winning coordinates. -/

@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Topology
namespace CQL.TiedBounds

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}
  (h : TiedBounds T u a r η C)
  {β : Sensitivity} {v : Valuation S}

include h in
theorem segment (hβ : 1 ≤ β) (hv : v ∈ closedBall u r)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ i ∈ WinningClasses a, |v i - u i| ≤ A)
    (hl : ∀ i ∉ WinningClasses a, |v i - u i| ≤ B) :
    ‖assessment T β v - closestAssessment T u‖ ≤ C * Real.exp (-((β : ℝ)*η)) +
      (C * (β : ℝ) * A + C * (β : ℝ) * Real.exp (-((β : ℝ)*η)) * B) := by
  let g := assessment T β
  let p := (AffineMap.lineMap u v : ℝ → Valuation S)
  have path : MapsTo p (Icc 0 1 : Set ℝ) (closedBall u r) :=
    (convex_closedBall u r).mapsTo_lineMap (mem_closedBall_self h.radius_pos.le) hv
  have deriv (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (g ∘ p) (fderiv ℝ g (p t) (v-u)) (Icc 0 1) t := by
    have hg : DifferentiableAt ℝ g (p t) := (hasFDerivAt_assessment T β (p t)).differentiableAt
    exact hg.hasFDerivAt.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap
  have bound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :=
    h.directional hβ (path (Ico_subset_Icc_self ht)) (v-u) hA hB hw hl
  apply (norm_sub_le_norm_sub_add_norm_sub _ (assessment T β u) _).trans
  rw [add_comm]
  refine add_le_add (h.center β hβ) ?_
  simpa only [g, p, Function.comp_apply, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero] using norm_image_sub_le_of_norm_deriv_le_segment_01' deriv bound

/-- Only winning coordinates shrink. -/
def tube (_ : TiedBounds T u a r η C) (A : ℝ) (β : Sensitivity) : Set (Valuation S) :=
  {v | v ∈ closedBall u r ∧ ∀ i ∈ WinningClasses a,
    |v i - u i| ≤ A * Real.exp (-((β : ℝ)*η))}

theorem mem_tube {A : ℝ} (hA : 0 ≤ A) : u ∈ h.tube A β :=
  ⟨mem_closedBall_self h.radius_pos.le, fun i _ => by
    rw [sub_self, abs_zero]
    exact mul_nonneg hA (Real.exp_pos _).le⟩

theorem fixed_mem_tube {A : ℝ} (ha : C ≤ A) (hβ : 1 ≤ β)
    (hv : v ∈ closedBall u r) (he : IsSVE T β v) : v ∈ h.tube A β := by
  refine ⟨hv, fun i hi => ?_⟩
  rw [congrFun (show v = assessment T β v from he) i]
  exact (h.pin β hβ v hv i hi).trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)

theorem tube_error {A : ℝ} (hA : 0 ≤ A) (hβ : 1 ≤ β) (hv : v ∈ h.tube A β) :
    ‖assessment T β v - closestAssessment T u‖ ≤
      (C * (1+A+r)) * (β : ℝ) * Real.exp (-((β : ℝ)*η)) := by
  have loser (i : S) (_ : i ∉ WinningClasses a) : |v i - u i| ≤ r :=
    (norm_le_pi_norm (v-u) i).trans ((dist_eq_norm v u).symm.trans_le (mem_closedBall.mp hv.1))
  apply (h.segment hβ hv.1 (mul_nonneg hA (Real.exp_pos _).le) h.radius_pos.le hv.2 loser).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right h.const_pos.le (show 1 ≤ (β : ℝ) from hβ)) (Real.exp_pos _).le) _).trans
  exact le_of_eq (by ring)

end CQL.TiedBounds
