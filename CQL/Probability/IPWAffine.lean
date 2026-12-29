module

public import CQL.Dynamics.NormalizedChainSets
public import CQL.Math.AffineLimits
public import CQL.Math.EulerWindows
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Normalized tracking on a general time mesh

For A.9 the limiting field is the normalized field, and the path is
the affine interpolation of the valuations. The extra coordinate
records a vanishing drift error as in the A.11 comparison. The grid
bound and the estimate on the final fractional interval are uniform
in the real starting time.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Set Filter
open scoped Topology NNReal ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

private theorem flow_bound (v : Valuation S) {B : ℝ} (hv : ‖v‖ ≤ B)
    (hl : ‖payoffMin T‖ ≤ B) (hu : ‖payoffMax T‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    ‖normalizedFlow T β t v‖ ≤ B := by
  let γ := fun r => normalizedFlow T β r v
  have hd : IsNormalizedTrajectoryOn T β γ (Icc 0 t) :=
    fun r hr => (normalizedFlow_trajectory T β v r hr.1).mono Icc_subset_Ici_self
  have hb : γ t ∈ valuationTrappingBox T v := by
    simpa only [γ, normalizedFlow_zero] using
      (hd.mapsTo_valuationTrappingBox (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩))
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hv)).2
  intro s
  rw [Real.norm_eq_abs]
  have hv' := abs_le.mp (show |v s| ≤ B from (norm_le_pi_norm _ _).trans hv)
  have hl' := abs_le.mp (show |payoffMin T s| ≤ B from (norm_le_pi_norm _ _).trans hl)
  have hu' := abs_le.mp (show |payoffMax T s| ≤ B from (norm_le_pi_norm _ _).trans hu)
  exact abs_le.mpr ⟨(le_min hv'.1 hl'.1).trans (hb.1 s),
    (hb.2 s).trans (max_le hv'.2 hu'.2)⟩

local notation "E" => Valuation S

theorem normalized_tracking (M : TimeMesh) (v p e : ℕ → E)
    {l : E} (hp : Tendsto p atTop (𝓝 l)) (he : Tendsto e atTop (𝓝 0))
    (hM : Tendsto M.step atTop (𝓝 0)) {B : ℝ} (hv : ∀ n, ‖v n‖ ≤ B)
    (ha : ∀ k, v (k+1) - v k =
      M.step k • (normalizedDrift T β (v k) + e k) + (p (k+1) - p k)) :
    TracksAllWindows (normalizedFlow T β) (M.affine v) := by
  let G (x : E × E) := (normalizedDrift T β x.1 + x.2, (0 : E))
  let a := fun k => (v k, e k)
  let q := fun k => (p k, e k)
  have hq : Tendsto q atTop (𝓝 (l,0)) := hp.prodMk_nhds he
  have step (k : ℕ) : a (k+1)-a k = M.step k • G (a k) + (q (k+1)-q k) := by
    refine Prod.ext (ha k) ?_
    change e (k+1)-e k = M.step k • (0 : E) + (e (k+1)-e k)
    rw [smul_zero, zero_add]
  have hG : ContDiff ℝ ∞ G :=
    (((contDiff_normalizedDrift T β).comp contDiff_fst).add contDiff_snd).prodMk contDiff_const
  obtain ⟨D,hD⟩ := he.norm.bddAbove_range
  let R := max (max B D) (max ‖payoffMin T‖ ‖payoffMax T‖)
  have br : B ≤ R := (le_max_left _ D).trans (le_max_left _ _)
  have r0 := ((norm_nonneg _).trans (hv 0)).trans br
  have vz (n : ℕ) : v n ∈ Metric.closedBall (0 : E) R := by
    simpa [Metric.mem_closedBall] using (hv n).trans br
  let Z := M.affine v
  have hZ {t : ℝ} (ht : 0 ≤ t) : ‖Z t‖ ≤ R := by
    obtain ⟨hl,hu⟩ := M.index_bounds ht
    simpa [Metric.mem_closedBall, Z] using
      M.affine_mem (convex_closedBall (0 : E) R) (vz _) (vz _) ⟨hl,hu.le⟩
  let K := Metric.closedBall (0 : E × E) R
  have hk : IsCompact K := isCompact_closedBall _ _
  have mem (n : ℕ) : a n ∈ K := by
    have ed : ‖e n‖ ≤ D := hD (mem_range_self n)
    have er : D ≤ R := (le_max_right B D).trans (le_max_left _ _)
    simpa only [K, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, a] using
      max_le ((hv n).trans br) (ed.trans er)
  obtain ⟨L,hL⟩ := hG.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall _ _) hk
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hG.continuous.continuousOn
  have jumps := M.jumps_of_euler a q G hM hq (.of_forall fun n => hC _ (mem n)) step
  have hj : Tendsto (fun n => dist (v (n+1)) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) _ jumps
    intro n
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hs := M.affine_left_asymptotic v hj
  let Y := fun t u => (normalizedFlow T β u (Z t), (0 : E))
  have hinit : Tendsto (fun t => dist (a (M.index t)) (Y t 0)) atTop (𝓝 0) := by
    have de := (he.comp M.tendsto_index).dist (tendsto_const_nhds (x := (0 : E)))
    have hh := hs.max de
    rw [dist_self, max_self] at hh
    exact hh.congr fun t => by
      simp only [Function.comp_apply, Y, a, Z, Prod.dist_eq, normalizedFlow_zero]
      rw [dist_comm (M.affine v t)]
  intro b hb ε hε
  have yLoc : ∀ᶠ t in atTop, ∀ u ∈ Icc 0 (b+1), Y t u ∈ K ∧
      HasDerivWithinAt (Y t) (G (Y t u)) (Icc 0 (b+1)) u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht u hu
    constructor
    · have h := flow_bound T β (Z t) (hZ ht)
        ((le_max_left _ ‖payoffMax T‖).trans (le_max_right _ _))
        ((le_max_right ‖payoffMin T‖ _).trans (le_max_right _ _)) hu.1
      simpa only [K, Y, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero] using
        max_le h r0
    · change HasDerivWithinAt (Y t) (normalizedDrift T β (normalizedFlow T β u (Z t)) + 0, (0 : E)) _ _
      rw [add_zero]
      exact ((normalizedFlow_trajectory T β (Z t) u hu.1).mono Icc_subset_Ici_self).prodMk
        (hasDerivWithinAt_const u _ (0 : E))
  have grid := M.grid_tracks_window a q G Y hb hM hq step hinit K (.of_forall mem) yLoc
    hL (le_max_left 0 C) (fun w hw => (hC _ hw).trans (le_max_right 0 C)) (ε/2) (half_pos hε)
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hs.eventually_lt_const (half_pos hε))
  filter_upwards [grid,eventually_ge_atTop r] with t ht hrt u hu
  have hg := ht u hu
  rw [Prod.dist_eq] at hg
  exact (dist_triangle _ (v (M.index (t+u))) _).trans_lt
    ((add_lt_add (hr _ (hrt.trans (le_add_of_nonneg_right hu.1)))
      (lt_of_le_of_lt (le_max_left _ _) hg)).trans_eq (add_halves ε))

end CQL.Probability.IPW
