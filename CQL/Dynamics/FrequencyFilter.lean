module

public import CQL.Dynamics.ForwardDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# The frequency filter and the invariant simplex

Appendix A, Lemma A.2, lines 188–197, equation (A.2) (PDF p. 49).
The scalar identity holds on finite intervals with derivatives relative to the interval.
-/

@[expose] public section

noncomputable section

open Set
open scoped Interval

namespace CQL

/-- Variation of constants for the scalar equation with unit decay. -/
theorem relaxation_integral_eq {a b : ℝ} {x f : ℝ → ℝ}
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (f u - x u) (Icc a b) u)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    x t = Real.exp (-(t - a)) * x a + ∫ u in a..t, Real.exp (-(t - u)) * f u := by
  simp only [neg_sub]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hk (u : ℝ) : HasDerivAt (fun w => Real.exp (w - t)) (Real.exp (u - t)) u := by
    simpa using ((hasDerivAt_id u).sub_const t).exp
  have hd (u : ℝ) (hu : u ∈ Icc a t) : HasDerivWithinAt (fun w => Real.exp (w - t) * x w)
      (Real.exp (u - t) * f u) (Icc a t) u := by
    convert (hk u).hasDerivWithinAt.mul ((hx u (hsub hu)).mono hsub) using 1
    ring
  have hkc : ContinuousOn (fun w => Real.exp (w - t)) (Icc a t) :=
    fun u _ => (hk u).continuousAt.continuousWithinAt
  have hc := hkc.mul (hf.mono hsub)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (HasDerivWithinAt.continuousOn hd)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (hc.intervalIntegrable_of_Icc ht.1)
  simp only [sub_self, Real.exp_zero, one_mul] at h
  linarith

/-- A lower bound on the forcing gives both the exponential interpolation and its minimum. -/
theorem relaxation_lower_bounds {a b c : ℝ} {x f : ℝ → ℝ}
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (f u - x u) (Icc a b) u)
    (hf : ContinuousOn f (Icc a b)) (hc : ∀ u ∈ Icc a b, c ≤ f u) {t : ℝ} (ht : t ∈ Icc a b) :
    Real.exp (-(t - a)) * x a + (1 - Real.exp (-(t - a))) * c ≤ x t ∧ min (x a) c ≤ x t := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hkernel : Continuous fun u : ℝ => Real.exp (-(t - u)) := by fun_prop
  have hconst := relaxation_integral_eq (x := fun _ => c) (f := fun _ => c)
    (fun u _ => by simpa using (hasDerivWithinAt_const u (Icc a b) c))
    continuousOn_const ht
  have hcmp := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.1
    ((hkernel.continuousOn.mul (continuousOn_const (c := c))).intervalIntegrable_of_Icc ht.1)
    ((hkernel.continuousOn.mul (hf.mono hsub)).intervalIntegrable_of_Icc ht.1)
    (fun u hu => mul_le_mul_of_nonneg_left (hc u (hsub hu)) (Real.exp_pos _).le)
  have hbound : Real.exp (-(t - a)) * x a + (1 - Real.exp (-(t - a))) * c ≤ x t := by
    rw [relaxation_integral_eq hx hf ht, sub_mul, one_mul]
    simp only [Pi.mul_apply] at hcmp
    linarith only [hconst, hcmp]
  refine ⟨hbound, le_trans ?_ hbound⟩
  have he : Real.exp (-(t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  calc
    min (x a) c = Real.exp (-(t - a)) * min (x a) c +
        (1 - Real.exp (-(t - a))) * min (x a) c := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr he))

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
    {a b : ℝ} {z : ℝ → Valuation S × Valuation S}

private theorem continuousOn_joint_propensity {I : Set ℝ}
    (hz : IsIntegralCurveOn z (fun _ => jointDrift T β) I) (s : S) :
    ContinuousOn (fun u => propensity T β (z u).1 s) I := by
  have h : Continuous fun v => propensity T β v s :=
    continuous_iff_continuousAt.mpr fun v => (hasFDerivAt_propensity_coord T β v s).continuousAt
  exact h.comp_continuousOn (continuous_fst.comp_continuousOn hz.continuousOn)

/-- An ambient solution started with positive unit mass retains it throughout a forward window. -/
theorem jointDrift_mapsTo_jointStateDomain
    (hinit : (z a).2 ∈ positiveSimplex S) (hz : IsIntegralCurveOn z (fun _ => jointDrift T β) (Icc a b)) :
    MapsTo z (Icc a b) (jointStateDomain S) := by
  intro t ht
  refine ⟨mem_univ _, fun s => ?_, ?_⟩
  · have h := (relaxation_lower_bounds (c := 0)
      (fun u hu => (jointTrajectory_deriv_coords hz hu s).2)
      (continuousOn_joint_propensity hz s) (fun u _ => (propensity_pos T β (z u).1 s).le) ht).1
    exact (mul_pos (Real.exp_pos _) (hinit.1 s)).trans_le (by simpa using h)
  · have hsum (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt (fun w => ∑ s, (z w).2 s)
        (1 * (1 - ∑ s, (z u).2 s)) (Icc a b) u := by
      have hd := HasDerivWithinAt.fun_sum (u := Finset.univ)
        (fun s _ => (jointTrajectory_deriv_coords hz hu s).2)
      simpa only [one_mul, Finset.sum_sub_distrib, sum_propensity] using hd
    have hmass : (∑ s, (z t).2 s) ∈ Icc 1 1 :=
      mem_Icc_of_relaxation (target := fun _ => 1) (rate := fun _ => 1) hsum (fun _ _ => one_pos)
        (fun _ _ => ⟨le_rfl, le_rfl⟩) (by rw [hinit.2]; exact ⟨le_rfl, le_rfl⟩) ht
    exact le_antisymm hmass.2 hmass.1

/-- Choose each class's propensity floor on the initial/payoff box, before specifying a path. -/
theorem exists_propensity_floor (T : ReducedTree S) (β : Sensitivity) (v₀ : Valuation S) :
    ∃ ℓ : Valuation S, (∀ s, 0 < ℓ s) ∧
      ∀ v ∈ valuationTrappingBox T v₀, ∀ s, ℓ s ≤ propensity T β v s := by
  choose ℓ hpos hbound using fun s =>
    exists_pos_le_propensity_on_isCompact T β s (isCompact_valuationTrappingBox T v₀)
  exact ⟨ℓ, hpos, fun v hv s => hbound s v hv⟩

/-- Equation (A.2) on an arbitrary window of an ambient joint integral curve. -/
theorem jointFrequency_integral_eq (hz : IsIntegralCurveOn z (fun _ => jointDrift T β) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (s : S) :
    (z t).2 s = Real.exp (-(t - a)) * (z a).2 s +
      ∫ u in a..t, Real.exp (-(t - u)) * propensity T β (z u).1 s :=
  relaxation_integral_eq (fun _ hu => (jointTrajectory_deriv_coords hz hu s).2)
    (continuousOn_joint_propensity hz s) ht

/-- The lower estimates in (A.2) on every existing joint trajectory. -/
theorem IsJointTrajectoryOn.frequency_lower_bounds (hz : IsJointTrajectoryOn T β z (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (s : S) {c : ℝ}
    (hc : ∀ v ∈ valuationTrappingBox T (z a).1, c ≤ propensity T β v s) :
    Real.exp (-(t - a)) * (z a).2 s + (1 - Real.exp (-(t - a))) * c ≤ (z t).2 s ∧
      min ((z a).2 s) c ≤ (z t).2 s :=
  relaxation_lower_bounds (fun _ hu => (jointTrajectory_deriv_coords hz.2 hu s).2)
    (continuousOn_joint_propensity hz.2 s) (fun _ hu => hc _ (hz.mapsTo_valuationTrappingBox hu)) ht

/-- Lemma A.2.p3 over the entire forward half-line. -/
theorem IsJointTrajectoryOn.frequency_sInf_pos (hz : IsJointTrajectoryOn T β z (Ici 0)) (s : S) :
    0 < sInf ((fun t => (z t).2 s) '' Ici 0) := by
  obtain ⟨ℓ, hpos, hbound⟩ := exists_propensity_floor T β (z 0).1
  apply (lt_min ((hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)).2.1 s) (hpos s)).trans_le
  apply le_csInf (s := (fun t => (z t).2 s) '' Ici 0) ⟨(z 0).2 s, 0, le_rfl, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have hzt : IsJointTrajectoryOn T β z (Icc 0 t) :=
    ⟨fun _ hu => hz.1 hu.1, hz.2.mono Icc_subset_Ici_self⟩
  exact (hzt.frequency_lower_bounds ⟨ht, le_rfl⟩ s (fun v hv => hbound v hv s)).2

end CQL
