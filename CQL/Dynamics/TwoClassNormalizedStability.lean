module

public import CQL.Dynamics.TwoClassConvergence
public import CQL.Math.ScalarInvariance
import Mathlib.Tactic.Linarith

/-! The normalized two-class system is Lyapunov stable at its unique fixed
point even when the scalar gap has a multiple zero. December 24, Corollary
C.4, physical p. 75, lines 3846–3847 and 3893–3898. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.TwoClasses

variable {S : Type*} [Fintype S] [DecidableEq S] (h : TwoClasses S)
variable (T : ReducedTree S) (β : Sensitivity) {p : Valuation S}

omit [Fintype S] [DecidableEq S] in
private theorem gap_cont : Continuous h.gap :=
  (continuous_apply h.first).sub (continuous_apply h.second)

private theorem gap_deriv {v : ℝ → Valuation S} (hv : IsNormalizedTrajectoryOn T β v (Ici 0))
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun s => h.gap (v s))
    (h.field T β (h.gap (v t))) (Ici 0) t := by
  apply ((hasDerivWithinAt_pi.mp (hv t ht) h.first).sub (hasDerivWithinAt_pi.mp (hv t ht) h.second)).congr_deriv
  change (assessment T β (v t) h.first - v t h.first) - (assessment T β (v t) h.second - v t h.second) =
    h.gap (h.target T β (h.gap (v t))) - h.gap (v t)
  rw [h.assessment_eq_gapTarget T β]
  dsimp [gap]
  ring

private theorem gap_sign {y : ℝ} (unique : ∀ w, IsSVE T β w → w=p) (hy : y ≠ h.gap p) :
    (y < h.gap p → 0 < h.field T β y) ∧ (h.gap p < y → h.field T β y < 0) := by
  have hn : h.field T β y ≠ 0 := by
    intro he
    have e : h.gap (h.target T β y) = y := sub_eq_zero.mp he
    have heq : IsSVE T β (h.target T β y) := by
      rw [IsSVE,h.assessment_eq_gapTarget T β,e]
    exact hy (e.symm.trans (congrArg h.gap (unique _ heq)))
  obtain ⟨v,h0,hv,_⟩ := exists_unique_normalized_forward T β (h.representative y)
  obtain ⟨w,hw,hl⟩ := h.normalized_tendsto T β hv
  rw [unique w hw] at hl
  have hi : h.gap (v 0) = y := by simp [h0,gap,representative,h.distinct.symm]
  have hc (t : ℝ) (_ : 0≤t) (e : h.gap (v t)=y) : h.field T β (h.gap (v t)) = h.field T β y := congrArg _ e
  have lim := h.gap_cont.continuousAt.tendsto.comp hl
  exact ⟨fun lt => scalar_positive_of_attraction (h.gap_deriv T β hv) hi hc lim lt hn,
    fun lt => scalar_negative_of_attraction (h.gap_deriv T β hv) hi hc lim lt hn⟩

include h in
theorem normalized_lyapunov (hp : IsSVE T β p) (unique : ∀ w, IsSVE T β w → w=p) :
    LyapunovStable univ (IsNormalizedTrajectoryOn T β) p := by
  intro ε hε
  have center := hp.trans (h.assessment_eq_gapTarget T β p)
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp
    (h.analytic_target T β (h.gap p)).continuousAt (ε/2) (half_pos hε)
  obtain ⟨d,hd,hinit⟩ := Metric.continuousAt_iff.mp h.gap_cont.continuousAt (r/2) (half_pos hr)
  refine ⟨min d (ε/2),lt_min hd (half_pos hε),fun q _ hn => ?_⟩
  obtain ⟨v,hv0,hv,_⟩ := exists_unique_normalized_forward T β q
  refine ⟨⟨v,hv0,hv⟩,fun w h0 hw => ?_⟩
  let L := h.gap p-r/2
  let U := h.gap p+r/2
  have hlo : L < h.gap p := by dsimp [L]; linarith
  have hhi : h.gap p < U := by dsimp [U]; linarith
  have hL := (h.gap_sign T β unique hlo.ne).1 hlo
  have hU := (h.gap_sign T β unique hhi.ne').2 hhi
  have hi := abs_lt.mp (hinit (hn.trans_le (min_le_left _ _)))
  have il : L ≤ h.gap (w 0) := by rw [h0]; dsimp [L]; linarith [hi.1]
  have iu : h.gap (w 0) ≤ U := by rw [h0]; dsimp [U]; linarith [hi.2]
  have low := scalar_lower_of_contact (h.gap_deriv T β hw) il (fun _ _ e => e ▸ hL)
  have high := scalar_upper_of_contact (h.gap_deriv T β hw) iu (fun _ _ e => e ▸ hU)
  have htgt (t : ℝ) (ht : 0≤t) : dist (assessment T β (w t)) p < ε/2 := by
    rw [h.assessment_eq_gapTarget T β (w t),center]
    apply hclose
    change |h.gap (w t)-h.gap p| < r
    obtain ⟨a,b⟩ : L ≤ h.gap (w t) ∧ h.gap (w t) ≤ U := ⟨low t ht,high t ht⟩
    dsimp [L,U] at a b
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  intro t ht
  apply lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ 3*ε/4)).mpr fun i => ?_) (by linarith)
  have hq : |w 0 i-p i| < ε/2 := by
    rw [h0]; exact (dist_le_pi_dist q p i).trans_lt (hn.trans_le (min_le_right _ _))
  have drive (s : ℝ) (hs : 0≤s) := abs_lt.mp ((dist_le_pi_dist (assessment T β (w s)) p i).trans_lt (htgt s hs))
  have deriv (s : ℝ) (hs : 0≤s) : HasDerivWithinAt (fun a => w a i) (assessment T β (w s) i - w s i) (Ici 0) s :=
    hasDerivWithinAt_pi.mp (hw s hs) i
  have wl := scalar_lower_of_contact (a:=p i-3*ε/4) deriv (by linarith [(abs_lt.mp hq).1])
    (fun s hs he => by linarith [(drive s hs).1]) t ht
  have wu := scalar_upper_of_contact (a:=p i+3*ε/4) deriv (by linarith [(abs_lt.mp hq).2])
    (fun s hs he => by linarith [(drive s hs).2]) t ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end CQL.TwoClasses
