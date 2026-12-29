module

public import CQL.Wine.Table
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar feedback and the exact indifference points

December Appendix C.3 and F.6. The payoff maps are differentiated on
an open neighborhood of every point in the closed interval, including
the two limiting deterministic policies.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Set

def slope (z q : ℝ) : ℝ := (2 - z) / (1 + q)^2 + (1 - z) / (2 - q)^2

variable {q : ℝ}

theorem means_derivative (z : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => means z t 0) ((2 - z) / (1 + q)^2) q ∧
    HasDerivAt (fun t => means z t 1) ((z - 1) / (2 - q)^2) q := by
  have h := hasDerivAt_id' q
  constructor
  · refine ((((h.const_mul 2).add_const z).div (h.const_add 1)
      (by dsimp; linarith [hq.1])).congr_deriv ?_)
    ring
  · refine ((((h.const_sub 1).add_const z).div (h.const_sub 2)
      (by dsimp; linarith [hq.2])).congr_deriv ?_)
    ring

theorem means_continuous (z : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : ContinuousAt (means z) q := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact (means_derivative z hq).1.continuousAt
  · exact (means_derivative z hq).2.continuousAt

theorem gap_derivative (z : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (gap z) (slope z q) q := by
  obtain ⟨hb, hc⟩ := means_derivative z hq
  refine (hb.sub hc).congr_deriv ?_
  unfold slope
  ring

theorem gap_continuous (z : ℝ) : ContinuousOn (gap z) (Icc 0 1) :=
  fun _ h => (gap_derivative z h).continuousAt.continuousWithinAt

theorem low_slope_bounds (hq : q ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ slope 0 q ∧ slope 0 q ≤ 3 := by
  have hl : 1 ≤ (1+q)^2 := by nlinarith [hq.1]
  have hr : 1 ≤ (2-q)^2 := by nlinarith [hq.2]
  have h₁ : 1 / 2 ≤ (2 - 0) / (1+q)^2 := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [hq.1, hq.2]
  have h₂ : (2 - 0) / (1+q)^2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h₃ : (1 - 0) / (2-q)^2 ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h₄ : 0 < (1 - 0) / (2-q)^2 := div_pos (by norm_num) (by linarith)
  unfold slope
  constructor <;> linarith

theorem high_slope_neg (hq : q ∈ Icc (0 : ℝ) 1) : slope (11/3) q < 0 :=
  add_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith [hq.1])))
    (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (by linarith [hq.2])))

theorem low_strictMono : StrictMonoOn (gap 0) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (gap_continuous 0)
  intro x hx
  have h := interior_subset hx
  rw [(gap_derivative 0 h).deriv]
  exact lt_of_lt_of_le (by norm_num) (low_slope_bounds h).1

theorem high_strictAnti : StrictAntiOn (gap (11/3)) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (gap_continuous _)
  intro x hx
  have h := interior_subset hx
  rw [(gap_derivative _ h).deriv]
  exact high_slope_neg h

def mixedShare : ℝ := 2 - Real.sqrt 3

theorem mixedShare_mem : mixedShare ∈ Ioo (1/4 : ℝ) (1/2) := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg 3
  unfold mixedShare
  constructor <;> nlinarith

theorem mixedShare_unit : mixedShare ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [mixedShare_mem.1], by linarith [mixedShare_mem.2]⟩

theorem low_mixed_means :
    means 0 mixedShare = fun _ => 1 - 1 / Real.sqrt 3 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp : 0 < 1 + (2 - Real.sqrt 3) := by nlinarith
  have hq : 0 < 2 - (2 - Real.sqrt 3) := by linarith
  funext i
  fin_cases i <;> dsimp [means, mixedShare] <;> field_simp <;> nlinarith

theorem low_gap_zero (hq : q ∈ Icc (0 : ℝ) 1) :
    (gap 0 q = 0 ↔ q^2 - 4*q + 1 = 0) ∧ (gap 0 q = 0 ↔ q = mixedShare) := by
  constructor
  · have hb : 0 < 1+q := by linarith [hq.1]
    have hc : 0 < 2-q := by linarith [hq.2]
    rw [gap, sub_eq_zero]
    dsimp [means]
    rw [div_eq_div_iff hb.ne' hc.ne']
    constructor <;> intro h <;> linarith
  · have hz : gap 0 mixedShare = 0 := by rw [gap, low_mixed_means, sub_self]
    exact ⟨fun h => low_strictMono.injOn hq mixedShare_unit (h.trans hz.symm), fun h => h ▸ hz⟩

theorem high_mixed_means : means (11/3) (2/3) = fun _ => 3 := by
  funext i
  fin_cases i <;> norm_num [means]

theorem high_gap_zero (hq : q ∈ Icc (0 : ℝ) 1) :
    gap (11/3) q = 0 ↔ q = 2/3 := by
  have hz : gap (11/3) (2/3) = 0 := by rw [gap, high_mixed_means, sub_self]
  exact ⟨fun h => high_strictAnti.injOn hq (by norm_num) (h.trans hz.symm), fun h => h ▸ hz⟩

end CQL.Wine
