module

public import CQL.Core.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cosh energy and quadratic bounds

December 24, Appendix I, physical pp. 148–149, lines 9446–9465. All
distances use the original sup norm. Only a floor on the final weights
and a bound on the initial valuation error enter the comparison.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real

theorem cosh_dissipation (u : ℝ) : cosh u - 1 ≤ u * sinh u := by
  have hp := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg u) (exp_pos u).le
  have hn := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hp
  rw [← exp_add,add_neg_cancel,exp_zero] at hn
  rw [cosh_eq,sinh_eq]
  linarith

theorem cosh_lower (u : ℝ) : u^2 / 2 ≤ cosh u - 1 := by
  have he : cosh u = 2 * sinh (|u| / 2)^2 + 1 := by
    calc
      _ = cosh (2 * (|u| / 2)) := by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cosh_abs]
      _ = _ := by rw [cosh_two_mul,cosh_sq]; ring
  have hp : 0 ≤ |u| / 2 := by positivity
  have hl := pow_le_pow_left₀ hp (self_le_sinh_iff.mpr hp) 2
  rw [div_pow,sq_abs] at hl
  linarith

theorem cosh_upper (u : ℝ) : cosh u - 1 ≤ (cosh u + 1) * u^2 := by
  by_cases hu : cosh u = 1
  · rw [hu,sub_self]
    positivity
  have hp : 0 < cosh u - 1 := sub_pos.mpr ((one_le_cosh u).lt_of_ne (Ne.symm hu))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (cosh u - 1)^2 := (sq _).symm
    _ ≤ (u * sinh u)^2 := pow_le_pow_left₀ hp.le (cosh_dissipation u) 2
    _ = _ := by rw [mul_pow,sinh_sq]; ring

variable {S : Type*} [Fintype S]

/-- Evaluate with frequencies for the joint field and with instantaneous
propensities for the normalized field. -/
def energy (β : Sensitivity) (c : ℝ) (v x : Valuation S) : ℝ :=
  ∑ s, x s * (cosh (β * (v s - c)) - 1)

theorem energy_lower [Nonempty S] (β : Sensitivity) (c : ℝ) (v x : Valuation S)
    {d : ℝ} (hd : 0 < d) (hx : ∀ s, d ≤ x s) :
    d / 2 * (β : ℝ)^2 * dist v (fun _ => c)^2 ≤ energy β c v x := by
  obtain ⟨i,hi,hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun s => |v s - c|) Finset.univ_nonempty
  have hv : dist v (fun _ => c) ≤ |v i - c| :=
    (dist_pi_le_iff (abs_nonneg _)).mpr fun s => hmax s (Finset.mem_univ _)
  have hs := pow_le_pow_left₀ dist_nonneg hv 2
  rw [sq_abs] at hs
  calc
    _ ≤ d / 2 * (β : ℝ)^2 * (v i - c)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = d * (((β : ℝ) * (v i - c))^2 / 2) := by ring
    _ ≤ x i * (cosh (β * (v i - c)) - 1) :=
      mul_le_mul (hx i) (cosh_lower _) (by positivity) (hd.le.trans (hx i))
    _ ≤ energy β c v x := Finset.single_le_sum (f := fun s => x s * (cosh (β * (v s-c)) - 1))
      (fun s _ => mul_nonneg (hd.le.trans (hx s)) (sub_nonneg.mpr (one_le_cosh _))) hi

theorem energy_upper (β : Sensitivity) (c : ℝ) (v x : Valuation S) {R : ℝ}
    (hv : dist v (fun _ => c) ≤ R) (hx : x ∈ positiveSimplex S) :
    energy β c v x ≤ (cosh (β * R) + 1) * (β : ℝ)^2 * dist v (fun _ => c)^2 := by
  let D := dist v (fun _ => c)
  have coord (s : S) : cosh (β * (v s - c)) - 1 ≤ (cosh (β * R) + 1) * (β : ℝ)^2 * D^2 := by
    have hs : |v s - c| ≤ D := dist_le_pi_dist v (fun _ => c) s
    have hc : cosh (β * (v s-c)) ≤ cosh (β * R) := by
      apply cosh_le_cosh.mpr
      rw [abs_mul, abs_mul, abs_of_nonneg β.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (hs.trans (hv.trans (le_abs_self _))) β.coe_nonneg
    have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at he
    apply (cosh_upper _).trans
    rw [mul_pow,← mul_assoc]
    have := cosh_pos (β * (v s - c))
    gcongr
  calc
    _ ≤ ∑ s, x s * ((cosh (β * R) + 1) * (β : ℝ)^2 * D^2) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (coord s) (hx.1 s).le
    _ = _ := by rw [← Finset.sum_mul,hx.2,one_mul]

/-- A uniform comparison at any positive sensitivity. The prefactor can
be chosen before the path, the observation time and the decay exponent. -/
theorem dist_of_energy [Nonempty S] {β : Sensitivity} (hβ : 0 < (β : ℝ))
    (c R : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ K > (0 : ℝ), ∀ (v x v₀ x₀ : Valuation S) (a : ℝ), (∀ s, d ≤ x s) →
      x₀ ∈ positiveSimplex S → dist v₀ (fun _ => c) ≤ R →
      energy β c v x ≤ exp (2*a) * energy β c v₀ x₀ →
      dist v (fun _ => c) ≤ K * exp a * dist v₀ (fun _ => c) := by
  let L := d / 2 * (β : ℝ)^2
  let U := (cosh (β * R) + 1) * (β : ℝ)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := mul_pos (add_pos (cosh_pos _) one_pos) (pow_pos hβ 2)
  let K := √(U/L)
  have hK : 0 < K := sqrt_pos.2 (div_pos hU hL)
  refine ⟨K,hK,fun v x v₀ x₀ a hx hx₀ hv₀ he => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hL
  calc
    _ ≤ energy β c v x := energy_lower β c v x hd hx
    _ ≤ exp (2*a) * energy β c v₀ x₀ := he
    _ ≤ exp (2*a) * (U * dist v₀ (fun _ => c)^2) :=
      mul_le_mul_of_nonneg_left (energy_upper β c v₀ x₀ hv₀ hx₀) (exp_pos _).le
    _ = _ := by
      have hk : L * K^2 = U := by
        dsimp only [K]
        rw [sq_sqrt (div_pos hU hL).le, mul_div_cancel₀ _ hL.ne']
      rw [← hk, two_mul, exp_add]
      ring

end CQL.Balanced
