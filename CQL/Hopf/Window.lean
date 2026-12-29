module

public import CQL.Hopf.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A single amplitude and parameter window controls every small orbit -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

theorem lower_pos : 0 < lower := by norm_num [lower]
theorem upper_pos : 0 < upper := by norm_num [upper]

theorem scaled_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Small (u/r) := by
  obtain ⟨a,ha,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eventually_small
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨a*r,mul_pos ha hr,fun _ hu =>
    hs ⟨div_pos hu.1 hr,(div_lt_iff₀ hr).mpr hu.2⟩⟩

theorem scaled_band (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 (0:ℝ), (beta (u/r) : ℝ) ∈ Icc (8-δ) (8+δ) := by
  have hc : ContinuousAt (fun u : ℝ => 8+8*k*(u/r)^2) 0 := by fun_prop
  exact hc (Icc_mem_nhds (by simpa using hδ) (by simpa using hδ))

/-- The window and the radial chart are independent of the candidate
trajectory and of the choice of β within the indicated interval. -/
structure Window (d δ : ℝ) : Prop where
  amplitude : 0 < d
  width : 0 < δ
  regular : ∀ u ∈ Ioc 0 d, Small u
  lower_scaled : ∀ u ∈ Ioc 0 d, Small (u/lower) ∧ (beta (u/lower):ℝ) ∈ Icc (8-δ) (8+δ)
  upper_scaled : ∀ u ∈ Ioc 0 d, Small (u/upper) ∧ (beta (u/upper):ℝ) ∈ Icc (8-δ) (8+δ)
  response : ∀ n ∈ unit, ∀ u ∈ Ioc 0 d, ∀ b ∈ Icc (8-δ) (8+δ), 0 < gain n u b

theorem window_exists : ∃ d δ, Window d δ := by
  have hg : ∀ᶠ p in 𝓝 ((0:ℝ),(8:ℝ)), ∀ n ∈ unit, 0 < gain n p.1 p.2 := by
    apply compact_test compact_unit
    intro n hn
    rw [← nhds_prod_eq]
    exact (gain_cont n 8) (lt_mem_nhds (by simp [gain_zero hn]))
  obtain ⟨η,hη,h⟩ := Metric.mem_nhds_iff.mp hg
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), u < η ∧ Small u ∧
      (Small (u/lower) ∧ (beta (u/lower):ℝ) ∈ Icc (8-η/2) (8+η/2)) ∧
      (Small (u/upper) ∧ (beta (u/upper):ℝ) ∈ Icc (8-η/2) (8+η/2)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη),eventually_small,
      scaled_small lower_pos,scaled_small upper_pos,
      mem_nhdsWithin_of_mem_nhds (scaled_band lower (half_pos hη)),
      mem_nhdsWithin_of_mem_nhds (scaled_band upper (half_pos hη))] with u hu hs h₁ h₂ h₃ h₄
    exact ⟨hu,hs,⟨h₁,h₃⟩,h₂,h₄⟩
  obtain ⟨d,hd,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨d,η/2,hd,half_pos hη,fun _ hu => (hsmall hu).2.1,fun _ hu => (hsmall hu).2.2.1,
    fun _ hu => (hsmall hu).2.2.2,?_⟩
  intro n hn u hu b hb
  refine h (show (u,b) ∈ Metric.ball ((0:ℝ),(8:ℝ)) η from ?_) n hn
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hu.1,max_lt_iff,Real.dist_eq]
  exact ⟨(hsmall hu).1,abs_lt.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩⟩

namespace Window
variable {d δ u b : ℝ} {n : Pair} (h : Window d δ)
include h

theorem shape_mono (hn : n ∈ unit) : StrictMonoOn (shape n) (Icc 0 d) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun r _ => (radius_partial 1 n r).continuousAt.continuousWithinAt)
    (fun r _ => (radius_partial 1 n r).hasDerivWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  exact ((h.regular _ (Ioo_subset_Ioc_self hr)).at_one hn).2

theorem test_mono (hn : n ∈ unit) (hu : u ∈ Ioc 0 d) :
    StrictMonoOn (test n u) (Icc (8-δ) (8+δ)) := by
  have hd (b : ℝ) := test_deriv (n := n) (u := u) ((h.regular _ hu).frame hn one_band).regular b
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun b _ => (hd b).continuousAt.continuousWithinAt)
    (fun b _ => (hd b).hasDerivWithinAt)
    (fun b hb => mul_pos hu.1 (h.response _ hn _ hu _ (interior_subset hb)))

theorem test_bracket (hn : n ∈ unit) (hu : u ∈ Ioc 0 d) (hb : b ∈ Icc (8-δ) (8+δ))
    (hz : test n u b = 0) : (beta (u/upper) : ℝ) < b ∧ b < (beta (u/lower) : ℝ) := by
  have hm := (h.test_mono hn hu).monotoneOn
  constructor
  · obtain ⟨hs,hβ⟩ := h.upper_scaled _ hu
    have hr : upper ∈ band := right_mem_Icc.mpr lower_lt_upper.le
    have hv := hs.test_scaled hn hr
    rw [div_mul_cancel₀ _ upper_pos.ne'] at hv
    have hneg : test n u (beta (u/upper) : ℝ) < 0 := by
      rw [hv]
      exact mul_neg_of_pos_of_neg hs.1 (mul_neg_of_pos_of_neg (hs.speed_pos hn hr)
        (mul_neg_of_pos_of_neg (hs.frame hn hr).monotone (hs.at_upper hn)))
    exact lt_of_not_ge (fun he => hneg.not_ge (hz.symm.trans_le (hm hb hβ he)))
  · obtain ⟨hs,hβ⟩ := h.lower_scaled _ hu
    have hr : lower ∈ band := left_mem_Icc.mpr lower_lt_upper.le
    have hv := hs.test_scaled hn hr
    rw [div_mul_cancel₀ _ lower_pos.ne'] at hv
    have hpos : 0 < test n u (beta (u/lower) : ℝ) := by
      rw [hv]
      exact mul_pos hs.1 (mul_pos (hs.speed_pos hn hr)
        (mul_pos (hs.frame hn hr).monotone (hs.at_lower hn)))
    exact lt_of_not_ge (fun he => hpos.not_ge ((hm hβ hb he).trans_eq hz))

end Window
end CQL.Cycling.Hopf
