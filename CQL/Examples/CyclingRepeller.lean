module

public import CQL.Examples.CyclingLinearization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A strict local repelling neighborhood for the actual E.1 planar differential
equation above eight. A quadratic form adapted to the two conjugate roots
controls the nonlinear remainder of the Fréchet derivative. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Cycling

def planarEnergy (u : ℝ × ℝ) : ℝ := u.1^2-u.1*u.2+u.2^2

def energySlope (u w : ℝ × ℝ) : ℝ := (2*u.1-u.2)*w.1+(2*u.2-u.1)*w.2

theorem norm_sq_le_energy (u : ℝ × ℝ) : ‖u‖^2 ≤ 2*planarEnergy u := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |u.1| |u.2| with h | h
  · rw [max_eq_right h,sq_abs,planarEnergy]
    nlinarith [sq_nonneg (u.1-u.2),sq_nonneg u.1]
  · rw [max_eq_left h,sq_abs,planarEnergy]
    nlinarith [sq_nonneg (u.1-u.2),sq_nonneg u.2]

theorem energy_pos {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < planarEnergy u := by
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hu),norm_sq_le_energy u]

theorem energySlope_atJacobian (β : Sensitivity) (u : ℝ × ℝ) :
    energySlope u (planarJacobian β u) = ((β:ℝ)/4-2)*planarEnergy u := by
  rw [energySlope,planarJacobian_apply,planarEnergy]
  ring

private theorem abs_energySlope (u w : ℝ × ℝ) : |energySlope u w| ≤ 6 * ‖u‖ * ‖w‖ := by
  have a : |u.1| ≤ ‖u‖ := norm_fst_le u
  have b : |u.2| ≤ ‖u‖ := norm_snd_le u
  have bound (x y : ℝ) (hx : |x| ≤ ‖u‖) (hy : |y| ≤ ‖u‖) : |2*x-y| ≤ 3*‖u‖ := by
    have H := abs_sub (2*x) y
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
    linarith
  calc
    |energySlope u w| ≤ |2*u.1-u.2| * |w.1| + |2*u.2-u.1| * |w.2| := by
      simpa only [abs_mul,energySlope] using abs_add_le ((2*u.1-u.2)*w.1) ((2*u.2-u.1)*w.2)
    _ ≤ 3*‖u‖*‖w‖ + 3*‖u‖*‖w‖ := add_le_add
      (mul_le_mul (bound _ _ a b) (norm_fst_le w) (abs_nonneg _) (by positivity))
      (mul_le_mul (bound _ _ b a) (norm_snd_le w) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The error in the radial derivative is little-o of the positive quadratic
energy, on both sides of the crossing. -/
theorem energySlope_remainder (β : Sensitivity) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 center, |energySlope (p-center) (planarDrift β p) - ((β:ℝ)/4-2)*planarEnergy (p-center)| ≤
      η*planarEnergy (p-center) := by
  filter_upwards [(hasFDerivAt_planarDrift β).isLittleO.bound (show 0 < η/12 by positivity)] with p hp
  rw [planarDrift_center,sub_zero] at hp
  let u := p-center
  let w := planarDrift β p-planarJacobian β u
  have hw : ‖w‖ ≤ (η/12)*‖u‖ := hp
  have he : energySlope u (planarDrift β p) - ((β:ℝ)/4-2)*planarEnergy u = energySlope u w := by
    rw [← energySlope_atJacobian]
    dsimp [energySlope,w]
    ring
  change |energySlope u (planarDrift β p) - ((β:ℝ)/4-2)*planarEnergy u| ≤ _
  rw [he]
  calc
    |energySlope u w| ≤ 6*‖u‖*‖w‖ := abs_energySlope _ _
    _ ≤ 6*‖u‖*((η/12)*‖u‖) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ ≤ η*planarEnergy u := by nlinarith [mul_le_mul_of_nonneg_left (norm_sq_le_energy u) hη.le]

/-- Every solution in this neighborhood with a nonzero displacement has a
strictly positive outward energy derivative. The rate is uniform relative to
the energy all the way to the equilibrium. -/
theorem repelling_energy_neighborhood (β : Sensitivity) (hβ : 8 < (β:ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball center r,
      ((β:ℝ)/8-1)*planarEnergy (p-center) ≤ energySlope (p-center) (planarDrift β p) := by
  have he := energySlope_remainder β (show 0 < (β:ℝ)/8-1 by linarith)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r,hr,fun p hp => ?_⟩
  have hpt := h hp
  change |energySlope (p-center) (planarDrift β p) - ((β:ℝ)/4-2)*planarEnergy (p-center)| ≤ ((β:ℝ)/8-1)*planarEnergy (p-center) at hpt
  have hn := (abs_le.mp hpt).1
  linarith

theorem attracting_energy_neighborhood (β : Sensitivity) (hβ : (β:ℝ) < 8) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.ball center r,
      energySlope (p-center) (planarDrift β p) ≤ ((β:ℝ)/8-1)*planarEnergy (p-center) := by
  have he := energySlope_remainder β (show 0 < 1-(β:ℝ)/8 by linarith)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r,hr,fun p hp => ?_⟩
  have hpt := h hp
  change |energySlope (p-center) (planarDrift β p) - ((β:ℝ)/4-2)*planarEnergy (p-center)| ≤ (1-(β:ℝ)/8)*planarEnergy (p-center) at hpt
  have hn := (abs_le.mp hpt).2
  linarith

private theorem hasDerivWithinAt_energy {p : ℝ → ℝ×ℝ} {w : ℝ×ℝ} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt p w s t) :
    HasDerivWithinAt (fun v => planarEnergy (p v-center)) (energySlope (p t-center) w) s t := by
  have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t h).sub_const center.1
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t h).sub_const center.2
  apply (((h₁.pow 2).sub (h₁.mul h₂)).add (h₂.pow 2)).congr_deriv
  dsimp [energySlope]
  ring

/-- An orbit staying in the repelling neighborhood for a visit of length t
increases its quadratic displacement by at least exp((β/8-1)t). -/
theorem planar_repeller (β : Sensitivity) (hβ : 8 < (β:ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : ℝ), 0 ≤ T → ∀ p : ℝ → ℝ×ℝ,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt p (planarDrift β (p t)) (Icc 0 T) t) →
      MapsTo p (Icc 0 T) (Metric.ball center r) →
      Real.exp (((β:ℝ)/8-1)*T)*planarEnergy (p 0-center) ≤ planarEnergy (p T-center) := by
  obtain ⟨r,hr,h⟩ := repelling_energy_neighborhood β hβ
  refine ⟨r,hr,fun T hT p hp hstay => ?_⟩
  let c := (β:ℝ)/8-1
  let V (t : ℝ) := planarEnergy (p t-center)
  let dV (t : ℝ) := energySlope (p t-center) (planarDrift β (p t))
  let G (t : ℝ) := Real.exp (-c*t)*V t
  let dG (t : ℝ) := Real.exp (-c*t) * (dV t-c*V t)
  have deriv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt G (dG t) (Icc 0 T) t := by
    have he := (Real.hasDerivAt_exp (-c*t)).comp t ((hasDerivAt_id t).const_mul (-c))
    apply (he.hasDerivWithinAt.mul (hasDerivWithinAt_energy (hp t ht))).congr_deriv
    dsimp [dG,V,dV]
    ring
  have mono : MonotoneOn G (Icc 0 T) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht => (deriv t ht).continuousWithinAt)
    (fun t ht => (deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h _ (hstay (interior_subset ht)))))
  have he := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change Real.exp (-c*0)*V 0 ≤ Real.exp (-c*T)*V T at he
  simp only [mul_zero,Real.exp_zero,one_mul] at he
  calc
    Real.exp (c*T)*V 0 ≤ Real.exp (c*T)*(Real.exp (-c*T)*V T) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = V T := by rw [←mul_assoc,←Real.exp_add]; simp

private theorem energy_le_norm_sq (u : ℝ × ℝ) : planarEnergy u ≤ 3*‖u‖^2 := by
  have ha := (sq_le_sq₀ (norm_nonneg u.1) (norm_nonneg u)).mpr (norm_fst_le u)
  have hb := (sq_le_sq₀ (norm_nonneg u.2) (norm_nonneg u)).mpr (norm_snd_le u)
  simp only [Real.norm_eq_abs,sq_abs] at ha hb
  unfold planarEnergy
  nlinarith [sq_nonneg (u.1+u.2)]

/-- Every noncenter forward planar solution exits a fixed neighborhood of the
equilibrium. The conclusion uses the nonlinear differential equation. -/
theorem planar_source_exit (β : Sensitivity) (hβ : 8 < (β:ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : ℝ → ℝ×ℝ, p 0 ≠ center →
      (∀ t ∈ Ici (0:ℝ), HasDerivWithinAt p (planarDrift β (p t)) (Ici 0) t) →
      ∃ t ≥ 0, p t ∉ Metric.ball center r := by
  obtain ⟨r,hr,hgrow⟩ := planar_repeller β hβ
  refine ⟨r,hr,fun p hn hp => ?_⟩
  by_contra! hstay
  let V := planarEnergy (p 0-center)
  let c := (β:ℝ)/8-1
  have hV : 0 < V := energy_pos (sub_ne_zero.mpr hn)
  have hc : 0 < c := by dsimp [c]; linarith
  let T := 3*r^2/(c*V)
  have hT : 0 ≤ T := div_nonneg (by positivity) (mul_pos hc hV).le
  have h1 := hgrow T hT p (fun t ht => (hp t ht.1).mono (fun _ hx => hx.1)) (fun t ht => hstay t ht.1)
  have he : (c*T+1)*V = 3*r^2+V := by dsimp [T]; field_simp [hc.ne',hV.ne']
  have hu : ‖p T-center‖ ≤ r := (show dist (p T) center < r from hstay T hT).le
  have hb := (energy_le_norm_sq (p T-center)).trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hu) (by norm_num : (0:ℝ)≤3))
  have hl := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*T)) hV.le).trans h1
  rw [he] at hl
  linarith

end CQL.Cycling
