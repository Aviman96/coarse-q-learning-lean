module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar variational derivative, including the coincident trajectories

For two initial data the secant coefficient is the integral of the spatial
derivative over the segment between their solutions. The integrating factor
gives the exact increment of the time map. At coincident initial data this
is the usual exponential multiplier.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter MeasureTheory
open scoped Topology

theorem primitive_deriv {f : ℝ → ℝ} (hc : Continuous f) (t : ℝ) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..x, f y) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem integrating_factor {f q : ℝ → ℝ} (hc : Continuous q)
    (h : ∀ t ≥ 0, HasDerivWithinAt f (q t*f t) (Ici 0) t) (t : ℝ) (ht : 0 ≤ t) :
    f t = exp (∫ τ in (0:ℝ)..t, q τ) * f 0 := by
  let G (x : ℝ) := exp (-(∫ τ in (0:ℝ)..x, q τ)) * f x
  have hd (x) (hx : x ∈ Ici (0:ℝ)) : HasDerivWithinAt G 0 (Ici 0) x := by
    refine ((primitive_deriv hc x).neg.exp.hasDerivWithinAt.mul (h x hx)).congr_deriv ?_
    ring
  have hnorm := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hd (C := 0) (by simp) (show (0:ℝ) ∈ Ici 0 from le_rfl) ht
  have he : G t = G 0 := by simpa [sub_eq_zero] using hnorm
  simp only [G,intervalIntegral.integral_same,neg_zero,exp_zero,one_mul] at he
  rw [← he, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

theorem seg_slope {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    {f d : ℝ → ℝ} (hd : ∀ r ∈ Icc a b, HasDerivAt f (d r) r) (hc : Continuous d) :
    f y - f x = (∫ u in (0:ℝ)..1, d (x + u * (y-x))) * (y-x) := by
  have hf (u) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => f (x+v*(y-x))) (d (x+u*(y-x))*(y-x)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hm : x + u*(y-x) ∈ Icc a b := by
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hu.2),
          mul_le_mul_of_nonneg_left hy.1 hu.1]
      · nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hu.2),
          mul_le_mul_of_nonneg_left hy.2 hu.1]
    simpa only [Function.comp_def,one_mul] using
      (hd _ hm).comp u (((hasDerivAt_id' u).mul_const (y-x)).const_add x)
  rw [← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf ((show Continuous
      (fun u => d (x+u*(y-x))*(y-x)) by fun_prop).intervalIntegrable _ _)]
  simp

/-- Derivative of the time-P map at any interior initial condition.
The parametrized family may be continuously extended outside the strip by
clipping both time and initial data. -/
theorem time_deriv {a b z P : ℝ} (hz : z ∈ Ioo a b) (hP : 0 ≤ P)
    {f d A : ℝ → ℝ → ℝ} (hd : ∀ t ≥ 0, ∀ r ∈ Icc a b, HasDerivAt (f t) (d t r) r)
    (hcd : Continuous d.uncurry) (hA : Continuous A.uncurry)
    (hi : ∀ x ∈ Icc a b, A x 0 = x)
    (hm : ∀ x ∈ Icc a b, ∀ t ≥ 0, A x t ∈ Icc a b)
    (hh : ∀ x ∈ Icc a b, ∀ t ≥ 0, HasDerivWithinAt (A x) (f t (A x t)) (Ici 0) t) :
    HasDerivAt (fun x => A x P) (exp (∫ t in (0:ℝ)..P, d t (A z t))) z := by
  let q (x t : ℝ) := ∫ u in (0:ℝ)..1, d t (A z t + u*(A x t - A z t))
  have hq : Continuous q.uncurry := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) u => d p.2 (A z p.2 + u*(A p.1 p.2 - A z p.2)))
    change Continuous (fun p : (ℝ × ℝ) × ℝ =>
      d.uncurry (p.1.2,A.uncurry (z,p.1.2)+p.2*(A.uncurry p.1-A.uncurry (z,p.1.2))))
    fun_prop
  have hq' (x : ℝ) : Continuous (q x) := hq.comp (continuous_const.prodMk continuous_id)
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      A x P - A z P = exp (∫ t in (0:ℝ)..P, q x t) * (x-z) := by
    have hz' := Ioo_subset_Icc_self hz
    have h (t) (ht : 0 ≤ t) : HasDerivWithinAt (fun u => A x u - A z u)
        (q x t*(A x t - A z t)) (Ici 0) t := by
      refine ((hh x hx t ht).sub (hh z hz' t ht)).congr_deriv ?_
      exact seg_slope (hm z hz' t ht) (hm x hx t ht) (hd t ht)
        (hcd.comp (continuous_const.prodMk continuous_id))
    simpa only [hi x hx,hi z hz'] using integrating_factor (hq' x) h P hP
  have hc : Continuous (fun x => exp (∫ t in (0:ℝ)..P, q x t)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hq 0 P).rexp
  rw [hasDerivAt_iff_tendsto_slope]
  have hc' := (hc.continuousAt (x := z)).tendsto.mono_left (nhdsWithin_le_nhds
    (s := ({z} : Set ℝ)ᶜ))
  have heq : q z = fun t => d t (A z t) := by funext t; simp [q]
  simp only [heq] at hc'
  refine hc'.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)]
    with x hne hx
  have hxz : x ≠ z := hne
  rw [slope_def_field,he x (Ioo_subset_Icc_self hx),mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxz)]

end CQL.Cycling.Hopf
