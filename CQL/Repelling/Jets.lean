module

public import CQL.Repelling.Orbit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first three directional derivatives from the analytic remainder -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real

theorem scalar_jet (f g : ℝ → ℝ) (a b : ℝ)
    (hg : ∀ s, AnalyticAt ℝ g s)
    (he : ∀ s, f s = s*a + s^2*b + s^3*g s) :
    deriv f 0 = a ∧ iteratedDeriv 2 f 0 = 2*b ∧ iteratedDeriv 3 f 0 = 6*g 0 := by
  let L (s : ℝ) := s^1*a
  let Q (s : ℝ) := s^2*b
  let C (s : ℝ) := s^3*g s
  have hL : AnalyticAt ℝ L 0 := (analyticAt_id.fun_pow 1).fun_mul analyticAt_const
  have hQ : AnalyticAt ℝ Q 0 := (analyticAt_id.fun_pow 2).fun_mul analyticAt_const
  have hC : AnalyticAt ℝ C 0 := (analyticAt_id.fun_pow 3).fun_mul (hg _)
  have hc : f = L + Q + C := by
    funext s
    simp only [he,Pi.add_apply,L,Q,C,pow_one]
  have h (n : ℕ) : iteratedDeriv n f 0 =
      ((1:ℕ).descFactorial n:ℝ) * (0:ℝ)^(1-n)*a +
      ((2:ℕ).descFactorial n:ℝ) * (0:ℝ)^(2-n)*b + iteratedDeriv n C 0 := by
    rw [hc,iteratedDeriv_add (hL.add hQ).contDiffAt hC.contDiffAt,
      iteratedDeriv_add hL.contDiffAt hQ.contDiffAt]
    unfold L Q
    rw [iteratedDeriv_mul_const_field (fun s : ℝ => s^1),iteratedDeriv_pow,
      iteratedDeriv_mul_const_field (fun s : ℝ => s^2),iteratedDeriv_pow]
  obtain ⟨_,_,h₁⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := 1) (t := 2)
    (z₀ := 0) (R := C) hg (fun s => by rw [sub_zero])
  obtain ⟨_,_,h₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := 2) (t := 1)
    (z₀ := 0) (R := C) hg (fun s => by rw [sub_zero])
  obtain ⟨_,_,h₃⟩ := iteratedDeriv_mul_pow_sub_of_analytic (k := 3) (t := 0)
    (z₀ := 0) (R := C) hg (fun s => by rw [sub_zero])
  have a₁ := h 1
  have a₂ := h 2
  have a₃ := h 3
  rw [h₁] at a₁
  rw [h₂] at a₂
  rw [h₃] at a₃
  norm_num [Nat.descFactorial,Nat.factorial,iteratedDeriv_one] at a₁ a₂ a₃
  exact ⟨a₁,a₂,a₃⟩

end CQL.Repelling
