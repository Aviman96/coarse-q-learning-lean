module

public import CQL.Hopf.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # First return map in physical coordinates and learning time -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

/-- The orbit starts and ends on the positive ray, crossing it transversely.
No return to this entire ray occurs before time T. -/
def FirstReturn (β : Sensitivity) (x y T : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < T ∧ crosses β (cut x) ∧ crosses β (cut y) ∧
  ∃ q : ℝ → Pair, q 0 = cut x ∧ q T = cut y ∧ MapsTo q (Ici 0) square ∧
    (∀ t ≥ 0, HasDerivWithinAt q (planarDrift β (q t)) (Ici 0) t) ∧
    (∀ t ∈ Ioo 0 T, q t ∉ ray)

/-- Local first returns use the affine displacement X. Their derivative is
strictly between zero and one, and their hitting times vary continuously
at the fixed point. -/
def HyperbolicReturn (β : Sensitivity) (x T : ℝ) : Prop :=
  ∃ (P τ : ℝ → ℝ) (μ : ℝ), P x = x ∧ τ x = T ∧ ContinuousAt τ x ∧
    μ ∈ Ioo (0:ℝ) 1 ∧ HasDerivAt P μ x ∧
    ∀ᶠ u in 𝓝 x, FirstReturn β u (P u) (τ u)

def velocity (s : ℝ) (A : ℝ → ℝ → ℝ) (r t : ℝ) :=
  speed s (direction t) (restrictR (A r t))

def arrival (s : ℝ) (A : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∫ t in (0:ℝ)..turn, (velocity s A r t)⁻¹

variable {s : ℝ} {A : ℝ → ℝ → ℝ}

theorem Solutions.velocity_eq (hA : Solutions s A) {r t : ℝ} (hr : r ∈ band) (ht : 0 ≤ t) :
    velocity s A r t = speed s (direction t) (A r t) := by
  rw [velocity,restrictR_eq (hA.mem r hr _ ht)]

namespace Small

variable (h : Small s)
include h

theorem vel_cont (hA : Solutions s A) : Continuous (velocity s A).uncurry := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc := (h.frame (direction_unit p.2) (restrictR_mem (A p.1 p.2))).smoothS.continuousAt
  have hAcont := hA.cont
  exact hc.comp (f := fun z : ℝ × ℝ => ((direction z.2,restrictR (A.uncurry z)),s)) (by fun_prop)

theorem inv_vel_cont (hA : Solutions s A) :
    Continuous (fun p : ℝ × ℝ => (velocity s A p.1 p.2)⁻¹) :=
  (h.vel_cont hA).inv₀ (fun _ => (h.speed_pos (direction_unit _) (restrictR_mem _)).ne')

theorem arrival_cont (hA : Solutions s A) : Continuous (arrival s A) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r t => (velocity s A r t)⁻¹) (h.inv_vel_cont hA) 0 turn

theorem arrival_clock (hA : Solutions s A) {r : ℝ} {T : ℝ ≃o ℝ}
    (ht : ∀ t ∈ Icc 0 turn, HasDerivAt T (velocity s A r t)⁻¹ t)
    (ht0 : T 0 = 0) : arrival s A r = T turn := by
  have hc : Continuous (fun t => (velocity s A r t)⁻¹) :=
    (h.inv_vel_cont hA).comp (f := fun t => (r,t)) (by fun_prop)
  have hv : ∀ t ∈ uIcc 0 turn, HasDerivAt T (velocity s A r t)⁻¹ t := by
    rw [uIcc_of_le turn_pos.le]
    exact ht
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hc.intervalIntegrable _ _)).trans
    (by rw [ht0,sub_zero])

theorem first_return (hA : Solutions s A) {r : ℝ} (hr : r ∈ band) :
    FirstReturn (beta s) (offset s r) (offset s (A r turn)) (arrival s A r) := by
  have hc : Continuous (velocity s A r) :=
    (h.vel_cont hA).comp (continuous_const.prodMk continuous_id)
  obtain ⟨T,ht⟩ := clock_exists _ hc fun t =>
    let f := h.frame (direction_unit t) (restrictR_mem (A r t))
    ⟨f.slow,f.fast⟩
  have hmt := hA.mem _ hr turn turn_pos.le
  let q (u : ℝ) := point s (direction (T.symm u)) (A r (T.symm u))
  rw [h.arrival_clock hA (T := T) (fun t _ => ht.deriv t) ht.zero]
  refine ⟨h.offset_pos hr,h.offset_pos hmt,ht.pos turn_pos,h.crosses_axis hr,
    h.crosses_axis hmt,q,?_,?_,fun u hu => ?_,?_,fun u hu => ?_⟩
  · rw [show q 0 = point s (direction (T.symm 0)) (A r (T.symm 0)) from rfl,
      ht.symm_zero,direction_zero,hA.init _ hr,point_axis]
  · have he : direction turn = axis := by simpa using direction_period 0
    simp only [q,T.symm_apply_apply,he,point_axis]
  · exact (h.frame (direction_unit _) (hA.mem _ hr _ (ht.symm_nonneg hu))).interior
  · intro u hu
    refine h.physical_deriv (Y := A r) (T := T) (I := Ici 0) ?_
      (fun _ hx => ht.symm_nonneg hx) (fun _ hx => hA.mem _ hr _ hx) (hA.deriv r hr) u hu
    intro x hx
    rw [← hA.velocity_eq hr (ht.symm_nonneg hx)]
    exact ht.inverse x
  · have hturn : T.symm u ∈ Ioo 0 turn := by
      exact ⟨ht.symm_zero ▸ T.symm.strictMono hu.1,by simpa using T.symm.strictMono hu.2⟩
    exact fun hq => direction_ne hturn ((h.ray_iff (direction_unit _)
      (hA.mem r hr _ hturn.1.le)).mp hq)

theorem hyperbolic_return (hA : Solutions s A) {r : ℝ} (hr : r ∈ Ioo lower upper)
    (he : A r turn = r) :
    HyperbolicReturn (beta s) (offset s r) (arrival s A r) := by
  obtain ⟨μ,hμ,hP⟩ := h.multiplier hA hr
  have hd := offset_deriv s r
  have hp : 0 < s*dr s axis r := mul_pos h.1 (h.frame axis_unit (Ioo_subset_Icc_self hr)).monotone
  let g := hd.localInverse _ _ _ hp.ne'
  have hg : HasDerivAt g (s * dr s axis r)⁻¹ (offset s r) :=
    (hd.to_localInverse hp.ne').hasDerivAt
  have h0 : g (offset s r) = r := (hd.eventually_left_inverse hp.ne').self_of_nhds
  refine ⟨fun x => offset s (A (g x) turn),arrival s A ∘ g,μ,by simp [h0,he],
    by simp [h0],(h.arrival_cont hA).continuousAt.comp hg.continuousAt,hμ,?_,?_⟩
  · have hd' := (hd.hasDerivAt.comp_of_eq r hP he.symm)
    refine (hd'.comp_of_eq _ hg h0.symm).congr_deriv ?_
    rw [mul_comm _ μ,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  · have hu : ∀ᶠ u in 𝓝 (offset s r), g u ∈ band :=
      hg.continuousAt (Icc_mem_nhds (by rw [h0]; exact hr.1) (by rw [h0]; exact hr.2))
    filter_upwards [hu,hd.eventually_right_inverse hp.ne'] with x hx hxe
    have H := h.first_return hA hx
    rw [show offset s (g x) = x from hxe] at H
    exact H

end Small
end CQL.Cycling.Hopf
