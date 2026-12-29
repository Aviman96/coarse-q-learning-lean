module

public import CQL.Math.CompactSemiflow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local crossings near any regular point

The transverse segment is a horizontal interval in complex coordinates
centered at the point. The coordinate map may rotate any nonzero velocity
to the positive imaginary direction. Bounded speed controls the entire
short crossing window for all solutions in one compact set.
-/

@[expose] public section

noncomputable section

open Set Filter CQL.Persistence
open scoped Topology

namespace CQL.PlanarLimit

abbrev Plane := ℝ × ℝ

structure Transversal (F : Plane → Plane) (p : Plane) where
  L : Plane →L[ℝ] ℂ
  inj : Function.Injective L
  r : ℝ
  pos : 0 < r
  up : ∀ q, (L (q-p)).im = 0 → |(L (q-p)).re| ≤ r → 0 < (L (F q)).im

variable {F : Plane → Plane} {p q : Plane}

theorem transversal_of_ne (hc : Continuous F) (hp : F p ≠ 0) :
    Nonempty (Transversal F p) := by
  let e := Complex.equivRealProdCLM.symm
  have he : e (F p) ≠ 0 := (map_ne_zero_iff e e.injective).mpr hp
  let c := Complex.I / e (F p)
  have hn : c ≠ 0 := div_ne_zero Complex.I_ne_zero he
  let L : Plane →L[ℝ] ℂ := c • e.toContinuousLinearMap
  have applyL (x) : L x = c * e x := rfl
  have hi : Function.Injective L := fun _ _ h => e.injective (mul_left_cancel₀ hn h)
  let Y (x : ℝ) := e.symm ((x : ℂ) / c) + p
  have hY : Continuous Y := by unfold Y; fun_prop
  have hh : 0 < (L (F (Y 0))).im := by
    rw [applyL]
    simp [Y,c,div_mul_cancel₀ _ he]
  have h := (Complex.continuous_im.comp (L.continuous.comp (hc.comp hY))).tendsto 0
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (h.eventually_const_lt hh)
  refine ⟨L,hi,r/2,half_pos hr,?_⟩
  intro x hx hxr
  have heq : Y (L (x-p)).re = x := by
    have hc' : (((L (x-p)).re : ℝ) : ℂ) = L (x-p) := by
      exact Complex.ext rfl hx.symm
    unfold Y
    rw [hc', applyL, mul_div_cancel_left₀ _ hn, e.symm_apply_apply, sub_add_cancel]
  have hb : (L (x-p)).re ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hxr.trans_lt (half_lt_self hr)
  have hy : 0 < (L (F (Y (L (x-p)).re))).im := hB hb
  rwa [heq] at hy

namespace Transversal

variable (S : Transversal F p)

def chart (x : Plane) : ℂ := S.L (x-p)

def InteriorHit (x : Plane) : Prop := (S.chart x).im = 0 ∧ |(S.chart x).re| < S.r

theorem continuous_chart : Continuous S.chart :=
  S.L.continuous.comp (continuous_id.sub continuous_const)

theorem chart_injective : Function.Injective S.chart :=
  fun _ _ h => sub_left_inj.mp (S.inj h)

@[simp] theorem chart_center : S.chart p = 0 := by simp [chart]

theorem center : S.InteriorHit p := by simpa [InteriorHit] using S.pos

variable {K : Set Plane} {γ : ℝ → Plane}

theorem chart_deriv (hγ : Solution K F γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (S.chart ∘ γ) (S.L (F (γ t))) (Ici 0) t :=
  S.L.hasFDerivAt.comp_hasDerivWithinAt t ((hγ.curve t ht).sub_const p)

private theorem local_data (hc : Continuous F) (hq : S.InteriorHit q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ z, dist z q < ρ →
      |(S.chart z).re| < S.r ∧ |(S.chart z).re - (S.chart q).re| < ε ∧
        d ≤ (S.L (F z)).im := by
  let d := (S.L (F q)).im / 2
  have hd := S.up q hq.1 hq.2.le
  have hr := Complex.continuous_re.comp S.continuous_chart
  have huv := Complex.continuous_im.comp (S.L.continuous.comp hc)
  have h : ∀ᶠ z in 𝓝 q, |(S.chart z).re| < S.r ∧
      |(S.chart z).re - (S.chart q).re| < ε ∧ d ≤ (S.L (F z)).im := by
    filter_upwards [(hr.abs.tendsto q).eventually_lt_const hq.2,
      Metric.tendsto_nhds.mp (hr.tendsto q) ε hε,
      (huv.tendsto q).eventually_const_lt (half_lt_self hd)] with z hz he hd'
    exact ⟨hz, by simpa [Real.dist_eq] using he, hd'.le⟩
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨d,half_pos hd,ρ,hρ,fun _ hz => hball hz⟩

/-- All arrival times at least one unit from the initial endpoint admit
a two-sided window. The crossing time lies strictly within one unit. -/
theorem crossing (hc : Continuous F) (hK : IsCompact K)
    (hq : S.InteriorHit q) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 q, ∀ γ, Solution K F γ → ∀ x ≥ (1 : ℝ), γ x ∈ U →
      ∃ s ∈ Ioo (x-1) (x+1), S.InteriorHit (γ s) ∧
        |(S.chart (γ s)).re - (S.chart q).re| < ε := by
  obtain ⟨d,hd,ρ,hρ,hloc⟩ := S.local_data hc hq hε
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let τ := min (1/2) (ρ/2 / B)
  have hp : 0 < τ := lt_min (by norm_num) (div_pos (half_pos hρ) hB)
  have hτ : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : B * τ ≤ ρ/2 := (le_div_iff₀' hB).mp (min_le_right _ _)
  let U := {z | dist z q < ρ/2 ∧ |(S.chart z).im| < d * τ}
  have hU : U ∈ 𝓝 q := by
    have hpos : |(S.chart q).im| < d * τ := by rw [hq.1,abs_zero]; exact mul_pos hd hp
    exact inter_mem (Metric.ball_mem_nhds q (half_pos hρ))
      (((Complex.continuous_im.comp S.continuous_chart).abs.tendsto q).eventually_lt_const hpos)
  refine ⟨U,hU,?_⟩
  intro γ hγ x hx h
  let J := Icc (x-τ) (x+τ)
  have hJ : J ⊆ Ici (0:ℝ) := fun _ ht => le_trans (by linarith : 0 ≤ x-τ) ht.1
  have hxx : x ∈ J := ⟨by linarith, by linarith⟩
  have hnear (t) (ht : t ∈ J) : dist (γ t) q < ρ := by
    have hbound := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun s => F (γ s)) hγ.curve
      (C := B) (fun s hs => (hM _ (hγ.mem hs)).trans (le_max_left _ _)) (hJ hxx) (hJ ht)
    have hstep : ‖t-x‖ ≤ τ := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [ht.1,ht.2]
    have hb : dist (γ t) (γ x) ≤ ρ/2 := by
      rw [dist_eq_norm]
      exact hbound.trans ((mul_le_mul_of_nonneg_left hstep hB.le).trans hsmall)
    exact (dist_triangle (γ t) (γ x) q).trans_lt (by linarith [h.1])
  let y (t : ℝ) := (S.chart (γ t)).im
  have dy (t) (ht : t ∈ J) : HasDerivWithinAt y (S.L (F (γ t))).im J t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t (S.chart_deriv hγ (hJ ht))).mono hJ
  have mono : MonotoneOn (fun s => y s - d*s) J := by
    have hm (t) (ht : t ∈ J) :
        HasDerivWithinAt (fun s => y s - d*s) ((S.L (F (γ t))).im - d) J t :=
      (dy t ht).sub (by simpa using ((hasDerivAt_id' t).const_mul d).hasDerivWithinAt)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hm t ht).continuousWithinAt)
      (fun t ht => (hm t (interior_subset ht)).mono interior_subset) ?_
    exact fun t ht => sub_nonneg.mpr (hloc _ (hnear _ (interior_subset ht))).2.2
  have hle : x - τ ≤ x + τ := hxx.1.trans hxx.2
  have hx' : |y x| < d * τ := h.2
  have hz : (0 : ℝ) ∈ Icc (y (x-τ)) (y (x+τ)) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx'
    have h₃ := mono (left_mem_Icc.mpr hle) hxx hxx.1
    have h₄ := mono hxx (right_mem_Icc.mpr hle) hxx.2
    constructor <;> linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hle
    (show ContinuousOn y J from fun t ht => (dy t ht).continuousWithinAt) hz
  have ho := hloc _ (hnear _ hs)
  exact ⟨s,⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨he,ho.1⟩,ho.2.1⟩

end Transversal
end CQL.PlanarLimit
