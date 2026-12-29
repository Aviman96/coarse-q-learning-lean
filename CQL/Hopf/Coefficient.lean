module

public import CQL.Hopf.Scaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic coefficient at the critical sensitivity in physical time

The same radial polynomial as in the scaled annulus is used with the
unscaled displacement u. The corrected radial speed at β = 8 divided
by u³ tends to −97/27 uniformly in direction. There is no time change.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

theorem one_band : (1:ℝ) ∈ band := by norm_num [band,lower,upper]

theorem dr_one (n : Pair) (u : ℝ) : dr 1 n u = dr u n 1 := by unfold dr; ring

theorem Small.at_one {s : ℝ} (h : Small s) {n : Pair} (hn : n ∈ unit) :
    0 < shape n s ∧ 0 < dr 1 n s := by
  rw [shape_eq,dr_one]
  exact ⟨mul_pos h.1 (h.frame hn one_band).positive,(h.frame hn one_band).monotone⟩

def radialCoefficient (n : Pair) (u : ℝ) := (test n u 8 / dr 1 n u) / u^3

def extension (n : Pair) (u b : ℝ) :=
  (speed u n 1 * (dr u n 1 * rate u n 1) - 8*k*gain n u b) / dr 1 n u

theorem extension_cont {n : Pair} (hn : n ∈ unit) :
    ContinuousAt (fun p : Pair × ℝ × ℝ => extension p.1 p.2.1 p.2.2) (n,0,8) := by
  let f (p : Pair × ℝ × ℝ) : Param := ((p.1,1),p.2.1)
  have hc : ContinuousAt f (n,0,8) := by unfold f; fun_prop
  obtain ⟨hs,hl⟩ := zero_smooth (n,1) ⟨hn,one_band⟩
  have hd : ContinuousAt (fun p : Pair × ℝ × ℝ => dr 1 p.1 p.2.1) (n,0,8) := by
    unfold dr a b
    fun_prop
  exact (((hs.continuousAt.comp (f := f) hc).mul ((D_smooth.continuous.continuousAt.comp (f := f) hc).mul
    (hl.continuousAt.comp (f := f) hc))).sub (continuousAt_const.mul (gain_cont n 8))).div hd
      (by simp [dr_one])

theorem extension_zero {n : Pair} (hn : n ∈ unit) :
    extension n 0 8 = -(97/27) := by
  rw [extension,dr_one,speed_zero,dr_zero,rate_zero hn,gain_zero hn]
  norm_num [k]

theorem beta_above {u : ℝ} (hu : 0 < u) : 8 < (beta u : ℝ) :=
  lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) k_pos) (sq_pos_of_pos hu))

theorem Small.radialCoefficient_eq {u : ℝ} (h : Small u) {n : Pair} (hn : n ∈ unit) :
    ∃ b ∈ Ioo (8:ℝ) (beta u), radialCoefficient n u = extension n u b := by
  have hd (b : ℝ) := test_deriv (n := n) (u := u) (h.frame hn one_band).regular b
  obtain ⟨b,hb,he⟩ := exists_hasDerivAt_eq_slope (test n u) (fun b => u*gain n u b)
    (beta_above h.1) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have he' := (eq_div_iff (sub_pos.mpr (beta_above h.1)).ne').mp he
  have hm := h.test_scaled hn one_band
  rw [mul_one,flow] at hm
  rw [hm,show (beta u:ℝ)-8 = 8*k*u^2 by change 8+8*k*u^2-8 = _; ring] at he'
  refine ⟨b,hb,?_⟩
  have hd' := (h.at_one hn).2
  have hu := h.1
  unfold radialCoefficient extension
  field_simp
  linarith

theorem squeeze_above {P : ℝ × ℝ → Prop} (hp : ∀ᶠ p in 𝓝 ((0:ℝ),(8:ℝ)), P p) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∀ b ∈ Ioo (8:ℝ) (beta u), P (u,b) := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hp
  have hc : ContinuousAt (fun u : ℝ => 8+8*k*u^2) 0 := by fun_prop
  have he : 8+8*k*(0:ℝ)^2 < 8+d := by simpa using hd
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd,hc (gt_mem_nhds he)] with u hu hb b hv
  apply h
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hu,?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hv.1)]
  exact sub_lt_iff_lt_add'.mpr (hv.2.trans hb)

/-- The corrected physical radial velocity is linked to the exact field by
`physical_motion`. At β = 8 the first nonzero term is the negative cubic. -/
theorem critical_coefficient {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n ∈ unit, |radialCoefficient n u - (-(97/27))| < ε := by
  have hh : ∀ᶠ p in 𝓝 ((0:ℝ),(8:ℝ)), ∀ n ∈ unit,
      |extension n p.1 p.2 - (-(97/27))| < ε := by
    apply compact_test compact_unit
    intro n hn
    rw [← nhds_prod_eq]
    exact ((extension_cont hn).sub continuousAt_const).abs
      (gt_mem_nhds (by simpa [extension_zero hn] using he))
  filter_upwards [eventually_small,mem_nhdsWithin_of_mem_nhds (squeeze_above hh)] with u h hu n hn
  obtain ⟨b,hb,heq⟩ := h.radialCoefficient_eq hn
  rw [heq]
  exact hu b hb n hn

end CQL.Cycling.Hopf
