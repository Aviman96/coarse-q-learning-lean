module

public import CQL.Dynamics.CorrectiveContraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valuation errors with class-specific adjustment rates

Theorem D.2 (D.6), Appendix D, lines 1916–1953, physical PDF p. 71.
Comparing with a nonexpansive approximation in the payoff box requires
the covariance sign only on the box. The global D.1 bound controls the
error of replacing an arbitrary valuation by that approximation.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

/-- Finite-window estimate for a joint or normalized valuation curve. Here w may be
the coordinatewise projection onto the box and r is the true coordinate adjustment rate. -/
theorem CovarianceOnBox.error_le_of_box_approximation (hcov : CovarianceOnBox T β)
    {p : Valuation S} (hp : IsSVE T β p) {v w r : ℝ → Valuation S} {a b D t : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hr : ∀ s ∈ Icc 0 t, ∀ i, a ≤ r s i ∧ r s i ≤ b)
    (hv : ∀ s ∈ Icc 0 t, ∀ i, HasDerivWithinAt (fun u => v u i)
      (r s i * (assessment T β (v s) i-v s i)) (Icc 0 t) s)
    (hw : ∀ s ∈ Icc 0 t, w s ∈ payoffBox T ∧ ‖w s-p‖ ≤ ‖v s-p‖ ∧
      ‖v s-w s‖ ≤ Real.exp (-a*s)*D) :
    ‖v t-p‖ ≤ Real.exp (-a*t)*(‖v 0-p‖ + 2*b*assessmentDamping T β*D*t) := by
  let k := assessmentDamping T β
  let μ := b*(k+1)
  let u (s : ℝ) := v s-p
  let du (s : ℝ) (i : S) := r s i*(assessment T β (v s) i-v s i)
  have hk : 0 ≤ k := assessmentDamping_nonneg T β
  have hb : 0 ≤ b := ha.le.trans hab
  have hμa : a ≤ μ := by dsimp [μ]; nlinarith [mul_nonneg hb hk]
  have hpbox : p ∈ payoffBox T := (show p = assessment T β p from hp) ▸ assessment_mem_payoffBox T β p
  have hu (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt u (du s) (Icc 0 t) s :=
    (hasDerivWithinAt_pi.mpr (hv s hs)).sub_const p
  apply norm_le_exp_of_shifted_deriv_le (u := u) (du := du) (μ := μ) ht hu
  intro s hs
  let E := Real.exp (-a*s)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hG : ‖shiftedAssessment T β (v s) - shiftedAssessment T β p‖ ≤ k*‖u s‖+2*k*E*D := by
    calc
      _ ≤ ‖shiftedAssessment T β (v s)-shiftedAssessment T β (w s)‖ +
          ‖shiftedAssessment T β (w s)-shiftedAssessment T β p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2*k)*‖v s-w s‖ + k*‖w s-p‖ := add_le_add
        (shiftedAssessment_global_norm_sub_le T β _ _) (hcov.shifted_norm_sub_le (hw s hs).1 hpbox)
      _ ≤ (2*k)*(E*D) + k*‖u s‖ := add_le_add
        (mul_le_mul_of_nonneg_left (hw s hs).2.2 (by positivity)) (mul_le_mul_of_nonneg_left (hw s hs).2.1 hk)
      _ = _ := by ring
  have hC : 0 ≤ (μ-a)*‖u s‖ + (2*b*k*D)*E := by positivity [sub_nonneg.mpr hμa]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  have hri : 0 ≤ r s i := ha.le.trans (hr s hs i).1
  have hdiff : 0 ≤ μ-r s i*(k+1) := sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hr s hs i).2 (by positivity))
  have he : (du s + μ • u s) i = (μ-r s i*(k+1))*u s i +
      r s i * ((shiftedAssessment T β (v s)-shiftedAssessment T β p) i) := by
    change r s i*(assessment T β (v s) i-v s i) + μ*(v s i-p i) =
      _*(v s i-p i) + r s i*((k*v s i+assessment T β (v s) i)-(k*p i+assessment T β p i))
    rw [← congrFun (show p = assessment T β p from hp) i]
    ring
  rw [Real.norm_eq_abs,he]
  calc
    _ ≤ |(μ-r s i*(k+1))*u s i| + |r s i*((shiftedAssessment T β (v s)-shiftedAssessment T β p) i)| :=
      abs_add_le _ _
    _ ≤ (μ-r s i*(k+1))*‖u s‖ + r s i*(k*‖u s‖+2*k*E*D) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hdiff,abs_of_nonneg hri]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u s) i) hdiff)
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans hG) hri)
    _ ≤ (μ-a)*‖u s‖+(2*b*k*D)*E := by
      nlinarith only [mul_le_mul_of_nonneg_right (hr s hs i).1 (norm_nonneg (u s)),
        mul_le_mul_of_nonneg_right (hr s hs i).2 (show 0 ≤ 2*k*E*D by positivity)]

/-- Elementary time-uniform bound for the resonant decay factor in (D.6). -/
theorem exp_mul_affine_le {a C t U : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (ht : 0 ≤ t) (hU : 0 ≤ U) :
    Real.exp (-a*t) * (U+C*U*t) ≤ (1+C/a)*U := by
  have he := Real.exp_pos (-a*t)
  have he1 : Real.exp (-a*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ht1 : t*Real.exp (-a*t) ≤ 1/a := by
    rw [le_div_iff₀ ha]
    calc
      _ = (a*t)*Real.exp (-(a*t)) := by rw [neg_mul]; ring
      _ ≤ Real.exp (a*t)*Real.exp (-(a*t)) := mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (Real.add_one_le_exp (a*t))) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; simp
  calc
    _ = Real.exp (-a*t)*U + (t*Real.exp (-a*t))*(C*U) := by ring
    _ ≤ 1*U +(1/a)*(C*U) := add_le_add (mul_le_mul_of_nonneg_right he1 hU)
      (mul_le_mul_of_nonneg_right ht1 (mul_nonneg hC hU))
    _ = _ := by ring

theorem tendsto_exp_mul_affine_zero {a : ℝ} (ha : 0 < a) (U C : ℝ) :
    Tendsto (fun t => Real.exp (-a*t)*(U+C*t)) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h := (h0.const_mul U).add (h1.const_mul C)
  simp only [Real.rpow_zero,one_mul,Real.rpow_one,mul_zero,add_zero] at h
  exact h.congr fun t => by ring

end CQL
