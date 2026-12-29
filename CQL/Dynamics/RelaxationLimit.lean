module

public import CQL.Dynamics.FrequencyFilter
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limits and rates for the unit-rate frequency filter

Proposition A.8, Appendix A, lines 451–455 (physical PDF page 52).
The filter forgets its initial condition. For forcing with error bounded
by a multiple of exp(−t), its response may contain a factor t exp(−t).
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

/-- Starting anywhere in the interval, a constant forcing-error bound leaves
only the exponentially discounted initial error and that bound. -/
theorem relaxation_error_le {a t l r : ℝ} {x f : ℝ → ℝ}
    (hx : ∀ u ∈ Icc a t, HasDerivWithinAt x (f u - x u) (Icc a t) u)
    (hf : ContinuousOn f (Icc a t)) (hr : 0 ≤ r)
    (hbound : ∀ u ∈ Icc a t, |f u - l| ≤ r) (hat : a ≤ t) :
    |x t - l| ≤ Real.exp (-(t-a)) * |x a - l| + r := by
  let E := Real.exp (-(t-a))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hlow := (relaxation_lower_bounds (x := x) (f := f) (a := a) (b := t) (c := l-r) hx hf
    (fun u hu => by linarith [(abs_le.mp (hbound u hu)).1]) (t := t) ⟨hat,le_rfl⟩).1
  have hn (u : ℝ) (hu : u ∈ Icc a t) : HasDerivWithinAt (fun j => -x j)
      ((-f u)-(-x u)) (Icc a t) u := by
    convert (hx u hu).neg using 1
    ring
  have hhigh := (relaxation_lower_bounds (x := fun j => -x j) (f := fun j => -f j) (a := a) (b := t)
    (c := -l-r) hn hf.neg (fun u hu => by linarith [(abs_le.mp (hbound u hu)).2]) (t := t) ⟨hat,le_rfl⟩).1
  change E * x a + (1-E)*(l-r) ≤ x t at hlow
  change E * (-x a) + (1-E)*(-l-r) ≤ -x t at hhigh
  change |x t - l| ≤ E * |x a - l| + r
  apply abs_le.mpr
  constructor
  · nlinarith only [hlow,mul_nonneg hE hr,mul_le_mul_of_nonneg_left (neg_abs_le (x a - l)) hE]
  · nlinarith only [hhigh,mul_nonneg hE hr,mul_le_mul_of_nonneg_left (le_abs_self (x a - l)) hE]

/-- A convergent continuous forcing transfers its limit to every forward filter solution. -/
theorem tendsto_relaxation_of_tendsto (f x : ℝ → ℝ) (l : ℝ) (hf : ContinuousOn f (Ici 0))
    (hlim : Tendsto f atTop (𝓝 l))
    (hx : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt x (f u - x u) (Ici 0) u) :
    Tendsto x atTop (𝓝 l) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (half_pos hε)
  let a := max 0 A
  have hsmall : Tendsto (fun t : ℝ => Real.exp (-(t-a)) * |x a - l|) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.exp a * |x a - l|)
    rw [show (fun t : ℝ => Real.exp (-(t-a)) * |x a - l|) =
        (fun t => Real.exp (-t) * (Real.exp a * |x a-l|)) by
      funext t; rw [show -(t-a) = -t+a by ring,Real.exp_add,mul_assoc]]
    simpa only [zero_mul] using he
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp hsmall (ε/2) (half_pos hε)
  refine ⟨max a B,fun t ht => ?_⟩
  have hat := (le_max_left a B).trans ht
  have hsub : Icc a t ⊆ Ici 0 := fun u hu => (le_max_left 0 A).trans hu.1
  have h := relaxation_error_le (x := x) (f := f) (l := l) (r := ε/2)
    (fun u hu => (hx u (hsub hu)).mono hsub) (hf.mono hsub) (half_pos hε).le
    (fun u hu => (hA u ((le_max_right 0 A).trans hu.1)).le) hat
  have hBt := hB t ((le_max_right a B).trans ht)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))] at hBt
  change |x t-l| < ε
  linarith

/-- The exact loss of a polynomial factor when the forcing decays at the
filter's own exponential rate. -/
theorem relaxation_error_le_of_exp {x f : ℝ → ℝ} {l K t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc 0 t, HasDerivWithinAt x (f u-x u) (Icc 0 t) u)
    (hb : ∀ u ∈ Icc 0 t, |f u-l| ≤ K * Real.exp (-u)) :
    |x t-l| ≤ Real.exp (-t) * (|x 0-l| + K*t) := by
  let W (u : ℝ) := Real.exp u * (x u-l)
  have dW (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt W (Real.exp u * (f u-l)) (Icc 0 t) u := by
    apply ((Real.hasDerivAt_exp u).hasDerivWithinAt.mul ((hx u hu).sub_const l)).congr_deriv
    ring
  have hD (u : ℝ) (hu : u ∈ Icc 0 t) : ‖Real.exp u * (f u-l)‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp u * (K * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hb u hu) (Real.exp_pos _).le
      _ = K := by rw [mul_left_comm,← Real.exp_add]; simp
  have hW := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le dW hD
    (show 0 ∈ Icc 0 t from ⟨le_rfl,ht⟩) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  have h := (norm_le_norm_sub_add (W t) (W 0)).trans (add_le_add_left hW _)
  simp only [W,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),Real.exp_zero,one_mul,
    sub_zero,abs_of_nonneg ht] at h
  rw [Real.exp_neg,inv_mul_eq_div]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  linarith only [h]

end CQL
