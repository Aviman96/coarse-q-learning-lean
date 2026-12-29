module

public import CQL.Math.EulerWindows
public import CQL.Math.AffineLimits

/-! Uniform Euler tracking for the whole affine path. Both the starting
point of the comparison solution and the tested future point may be in
the interiors of their respective mesh intervals. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology NNReal
namespace CQL.TimeMesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affine_tracks_window (M : TimeMesh) (a p : ℕ → E) (F : E → E) (Y : ℝ → ℝ → E) {T : ℝ} (hT : 0 < T)
    (hstep : Tendsto M.step atTop (𝓝 0)) {l : E} (hp : Tendsto p atTop (𝓝 l))
    (ha : ∀ k, a (k+1)-a k = M.step k • F (a k) + (p (k+1)-p k))
    (hzero : ∀ t ≥ 0, Y t 0 = M.affine a t) (K : Set E) (haloc : ∀ᶠ k in atTop, a k ∈ K)
    (hloc : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 (T+1), Y t u ∈ K ∧
      HasDerivWithinAt (Y t) (F (Y t u)) (Icc 0 (T+1)) u)
    {L : ℝ≥0} (hL : LipschitzOnWith L F K) {B : ℝ} (hB : 0 ≤ B) (hfield : ∀ y ∈ K, ‖F y‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h ∈ Icc 0 T, dist (M.affine a (t+h)) (Y t h) < ε := by
  have jumps := M.jumps_of_euler a p F hstep hp (haloc.mono fun n hn => hfield _ hn) ha
  have left := M.affine_left_asymptotic a jumps
  have start : Tendsto (fun t => dist (a (M.index t)) (Y t 0)) atTop (𝓝 0) := by
    apply left.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hzero t ht,dist_comm]
  have grid := M.grid_tracks_window a p F Y hT hstep hp ha start K haloc hloc hL hB hfield (ε/2) (half_pos hε)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (left.eventually_lt_const (half_pos hε))
  filter_upwards [grid,eventually_ge_atTop R] with t ht htR u hu
  exact (dist_triangle _ (a (M.index (t+u))) _).trans_lt (by
    linarith [hR _ (htR.trans (le_add_of_nonneg_right hu.1)),ht u hu])

end CQL.TimeMesh
