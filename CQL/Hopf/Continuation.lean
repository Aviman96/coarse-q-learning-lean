module

public import CQL.Hopf.Robust
public import CQL.Hopf.Transport
import Mathlib.Tactic.Linarith

/-! # Compact trapping and forward continuation of all lifted trajectories -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric Persistence
open scoped Topology

abbrev Stays (s δ : ℝ) (z : ℝ → Lift) := Solution (cylinder δ) (lifted s) z

variable {s δ t T : ℝ} {z : ℝ → Lift} {I : Set ℝ}

theorem angle_deriv (hd : IsIntegralCurveOn z (fun _ => lifted s) I) (ht : t ∈ I) :
    HasDerivWithinAt (fun q => (z q).1.1) (angularSpeed s (z t) • spin (z t).1.1) I t :=
  by
    have hx := hasFDerivAt_fst.comp_hasDerivWithinAt t (hd t ht)
    have he := hasFDerivAt_fst.comp_hasDerivWithinAt t hx
    exact he

theorem radial_deriv (hd : IsIntegralCurveOn z (fun _ => lifted s) I) (ht : t ∈ I) :
    HasDerivWithinAt (fun q => (z q).1.2) (radialSpeed s (z t)) I t :=
  by
    have hx := hasFDerivAt_fst.comp_hasDerivWithinAt t (hd t ht)
    have he := hasFDerivAt_snd.comp_hasDerivWithinAt t hx
    exact he

theorem lift_decay (hd : IsIntegralCurveOn z (fun _ => lifted s) (Icc 0 T))
    (ht : t ∈ Icc 0 T) : (z t).2 = exp (-t) • (z 0).2 := by
  let G (q : ℝ) := exp q • (z q).2
  have he (q) (hq : q ∈ Icc 0 T) : HasDerivWithinAt G 0 (Icc 0 T) q := by
    have hd' : HasDerivWithinAt (fun v => (z v).2) (-(z q).2) (Icc 0 T) q :=
      by have h' := hasFDerivAt_snd.comp_hasDerivWithinAt q (hd q hq); exact h'
    refine ((hasDerivAt_exp q).hasDerivWithinAt.smul hd').congr_deriv ?_
    rw [smul_neg,neg_add_cancel]
  have hnorm := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ErrorVector)) he (C := 0) (by simp) (left_mem_Icc.mpr
      (ht.1.trans ht.2)) ht
  have hv : G t = G 0 := by simpa [sub_eq_zero] using hnorm
  simp only [G,exp_zero,one_smul] at hv
  rw [← hv,exp_neg,inv_smul_smul₀ (exp_pos _).ne']

theorem decay_bound (hm : z 0 ∈ cylinder δ)
    (hd : IsIntegralCurveOn z (fun _ => lifted s) (Icc 0 T))
    (ht : t ∈ Icc 0 T) : ‖(z t).2‖ ≤ exp (-t) * δ := by
  rw [lift_decay hd ht,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hm.2) (exp_pos _).le

theorem Trapping.stays (h : Trapping s δ) (hm : z 0 ∈ cylinder δ)
    (hd : IsIntegralCurveOn z (fun _ => lifted s) (Icc 0 T)) :
    MapsTo z (Icc 0 T) (cylinder δ) := by
  have hn (t) (ht : t ∈ Icc 0 T) : (z t).1.1 ∈ unit := by
    have he := energy_constant (c := fun q => angularSpeed s (z q))
      (fun q hq => angle_deriv hd hq) ht
    exact he.trans hm.1.1
  have he (t) (ht : t ∈ Icc 0 T) : (z t).2 ∈ closedBall (0:ErrorVector) δ := by
    apply mem_closedBall_zero_iff.mpr
    exact (decay_bound hm hd ht).trans (mul_le_of_le_one_left h.1.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)))
  have hb : MapsTo (fun q => (z q).1.2) (Icc 0 T) band := by
    refine band_trap (fun q hq => radial_deriv hd hq) hm.1.2 ?_ ?_
    · intro q hq hl
      have hu : (z q).1.2 ∈ band := hl.symm ▸ left_mem_Icc.mpr lower_lt_upper.le
      exact (h.2 _ ⟨⟨hn _ hq,hu⟩,he _ hq⟩).push hl
    · intro q hq hl
      have hu : (z q).1.2 ∈ band := hl.symm ▸ right_mem_Icc.mpr lower_lt_upper.le
      exact (h.2 _ ⟨⟨hn _ hq,hu⟩,he _ hq⟩).pull hl
  exact fun q hq => ⟨⟨hn q hq,hb hq⟩,he q hq⟩

theorem Small.continue_lift (h : Small s) (hδ : Trapping s δ) {w : Lift}
    (hw : w ∈ cylinder δ) : ∃ z, z 0 = w ∧ Stays s δ z := by
  have trap (T : ℝ) (_hT : 0 ≤ T) (z : ℝ → Lift) (h0 : z 0 = w)
      (hd : IsIntegralCurveOn z (fun _ => lifted s) (Icc 0 T)) :
      MapsTo z (Icc 0 T) (cylinder δ) :=
    hδ.stays (by rw [h0]; exact hw) hd
  obtain ⟨z,h0,hd,_⟩ := exists_unique_forward_of_compact (lifted s) (cylinder δ) w
    (compact_cylinder δ) hw (fun _ hz => h.lifted_smooth hz.1) trap
  exact ⟨z,h0,(fun t ht =>
    trap t ht z h0 (hd.mono Icc_subset_Ici_self) (right_mem_Icc.mpr ht)),hd⟩

theorem Small.lift_existing (h : Small s) (hδ : Trapping s δ) {w : Lift}
    (hw : w ∈ cylinder δ) {u : ℝ → State} (h0 : u 0 = state s w)
    (hu : IsSufficientTrajectoryOn baseTree (beta s) u (Ici 0)) :
    ∃ z, Stays s δ z ∧ EqOn u (state s ∘ z) (Ici 0) := by
  obtain ⟨z,hz,hd⟩ := h.continue_lift hδ hw
  have H := h.to_physical (fun _ ht => (hd.mem ht).1) hd.curve
  obtain ⟨η,_,_,unique⟩ := exists_unique_sufficient_forward baseTree (beta s)
    (state s w) (h.state_mem hw.1)
  exact ⟨z,hd,(unique _ h0 hu).trans (unique _ (by simp [hz]) H).symm⟩

end CQL.Cycling.Hopf
