module

public import CQL.Hopf.Continuation
public import CQL.Hopf.Contraction
public import CQL.Hopf.Cycle
import Mathlib.Tactic.Linarith

/-! # Tracking the periodic branch at the integrated physical angle -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

structure Aligned (s : ℝ) (z : ℝ → Lift) (θ : ℝ → ℝ) : Prop where
  match_dir : ∀ t ≥ 0, (z t).1.1 = direction (θ t)
  deriv : ∀ t ≥ 0, HasDerivAt θ (angularSpeed s (z t)) t

variable {s δ : ℝ} {Y : ℝ → ℝ} {z : ℝ → Lift} {θ : ℝ → ℝ}

theorem Small.phase (h : Small s) (hz : Stays s δ z) : ∃ θ, Aligned s z θ := by
  let c (t : ℝ) := angularSpeed s (z (max t 0))
  have hz' : Continuous (fun t => z (max t 0)) :=
    hz.curve.continuousOn.comp_continuous (f := fun t => max t 0) (by fun_prop)
      (fun _ => le_max_right _ _)
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hm := (hz.mem (show max t 0 ∈ Ici (0:ℝ) from le_max_right _ _)).1
    exact (h.angularSpeed_smooth hm).continuousAt.comp (f := fun t => z (max t 0)) hz'.continuousAt
  obtain ⟨p,hp⟩ := direction_covers (hz.mem (show (0:ℝ) ∈ Ici 0 from le_rfl)).1.1
  let Θ (t : ℝ) := p + ∫ u in (0:ℝ)..t, c u
  have hd (t) (ht : 0 ≤ t) : HasDerivAt Θ (angularSpeed s (z t)) t := by
    refine ((primitive_deriv hc t).const_add p).congr_deriv ?_
    simp only [c,max_eq_left ht]
  refine ⟨Θ,?_,hd⟩
  exact direction_identify (Y := fun t => (z t).1.1) (Z := fun t => direction (Θ t))
    (c := fun t => angularSpeed s (z t)) (fun _ ht => angle_deriv hz.curve ht)
    (fun t ht => ((direction_deriv _).scomp t (hd t ht)).hasDerivWithinAt)
    (by simp [Θ,hp])

theorem discrepancy_small (δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z, Stays s δ z → ‖(z t).2‖ < ε := by
  have hc : Tendsto (fun t => exp (-t) * δ) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const δ
  filter_upwards [eventually_ge_atTop (0:ℝ),hc.eventually (gt_mem_nhds he)] with t ht hu z hz
  exact (decay_bound (hz.mem le_rfl) (hz.curve.mono Icc_subset_Ici_self)
    (right_mem_Icc.mpr ht)).trans_lt hu

theorem Small.uniform_forcing (h : Small s) (δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ z, Stays s δ z → |forcing s (z t)| < ε := by
  obtain ⟨d,hd,hsmall⟩ := Metric.mem_nhds_iff.mp (h.forcing_small he)
  filter_upwards [eventually_ge_atTop (0:ℝ),discrepancy_small (s := s) δ hd] with t ht hu z hz
  exact hsmall (mem_ball_zero_iff.mpr (hu z hz)) _ (hz.mem ht).1

theorem Small.shadow (h : Small s) (hδ : Trapping s δ) (hy : Branch s Y) {ε : ℝ}
    (he : 0 < ε) : ∀ᶠ t in atTop, ∀ z, Stays s δ z → ∀ θ, Aligned s z θ →
      |(z t).1.2 - Y (θ t)| < ε := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0:ℝ)).and (h.uniform_forcing δ (mul_pos h.decay_pos (half_pos he))))
  have h₀ : 0 ≤ a := (ha a le_rfl).1
  have htime : Tendsto (fun t : ℝ => t-a) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have hh : Tendsto (fun t : ℝ => exp (-(decay s)*(t-a))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (f := fun t : ℝ => t-a) (neg_neg_of_pos h.decay_pos)).mpr htime)
  filter_upwards [eventually_ge_atTop a,hh.eventually (gt_mem_nhds (half_pos he))]
    with t ht hu z hz θ hθ
  have hd (q) (hq : 0 ≤ q) :
      HasDerivWithinAt (fun x => (z x).1.2)
        (angularSpeed s (z q) * flow s (z q).1.1 (z q).1.2 + forcing s (z q)) (Ici 0) q := by
    rw [forcing,add_sub_cancel]
    exact radial_deriv hz.curve hq
  have hd' (q) (hq : 0 ≤ q) : HasDerivWithinAt (Y ∘ θ)
      (angularSpeed s (z q) * flow s (z q).1.1 (Y (θ q))) (Ici 0) q := by
    rw [hθ.match_dir _ hq,mul_comm]
    exact ((hy.deriv _).comp q (hθ.deriv q hq)).hasDerivWithinAt
  refine (h.compare h₀ (half_pos he) (N := fun q => (z q).1.1)
    (c := fun q => angularSpeed s (z q)) (e := fun q => forcing s (z q))
    (fun _ hq => (hz.mem hq).1.1) (fun _ hq => (hδ.2 _ (hz.mem hq)).lower_speed.le)
    (fun _ hq => (hz.mem hq).1.2) (fun _ _ => hy.band_mem _) hd hd'
    (fun q hq => (ha q hq).2 z hz) t ht).trans_lt ?_
  exact (add_lt_add_right hu _).trans_eq (add_halves ε)

end CQL.Cycling.Hopf
