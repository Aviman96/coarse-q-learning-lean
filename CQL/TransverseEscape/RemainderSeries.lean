module

public import CQL.TransverseEscape.Stopped
public import CQL.TransverseEscape.Truncation
import Mathlib.Tactic.FieldSimp

/-!
# The deterministic remainder series

December 24, Appendix A, lines 2616–2625.
For dates at least `n ≥ 1`, both error terms have a single comparison
with the first difference of the reciprocal square root. The prefactor
tends to zero without any specified rate on the primitive tails.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open MeasureTheory Filter Set
open scoped Topology

namespace Remainder

/-- After summation this coefficient is divided by `√n`. -/
def numerator (K C : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  4*K*((K^2+C) / Real.sqrt (n : ℝ) + g (Real.sqrt (n : ℝ)))

def difference (k : ℕ) : ℝ :=
  1 / Real.sqrt (k : ℝ) - 1 / truncationLevel k

variable {K C χ : ℝ} {g : ℝ → ℝ} {n k : ℕ}

theorem numerator_nonneg (hK : 0 < K) (hC : 0 < C) (hg : ∀ b, 0 ≤ g b) (n : ℕ) :
    0 ≤ numerator K C g n := by
  unfold numerator
  exact mul_nonneg (by positivity) (add_nonneg (by positivity) (hg _))

theorem numerator_tendsto (K C : ℝ) (hlim : Tendsto g atTop (𝓝 0)) :
    Tendsto (numerator K C g) atTop (𝓝 0) := by
  have hr : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun k : ℕ => (K^2+C) / Real.sqrt (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  unfold numerator
  simpa only [Function.comp_apply,add_zero,mul_zero] using
    (hc.add (hlim.comp hr)).const_mul (4*K)

theorem reciprocal {s b : ℝ} (hs : 0 < s) (hsb : s ≤ b) (he : b^2 = s^2 + 1) :
    1/b^3 ≤ 2 * (1/s - 1/b) := by
  have hb := hs.trans_le hsb
  have hid : (b+s)*(b-s) = 1 := by nlinarith only [he]
  have hp : s ≤ (2*b^2)*(b-s) := by
    calc
      s = (s*(b+s))*(b-s) := by rw [mul_assoc,hid,mul_one]
      _ ≤ (b*(b+b))*(b-s) := mul_le_mul_of_nonneg_right
        (mul_le_mul hsb (add_le_add_right hsb b) (by positivity) hb.le) (sub_nonneg.mpr hsb)
      _ = _ := by ring
  field_simp
  nlinarith only [hp]

theorem reciprocal_step (hk : 1 ≤ k) :
    1 / (truncationLevel k)^3 ≤ 2 * difference k := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  refine reciprocal (Real.sqrt_pos_of_pos hkp) (Real.sqrt_le_sqrt (by linarith)) ?_
  rw [truncationLevel_sq,Real.sq_sqrt hkp.le]

theorem difference_nonneg (hk : 1 ≤ k) : 0 ≤ difference k := by
  have hp := truncationLevel_pos k
  have h : 0 ≤ 2 * difference k := (show 0 ≤ 1 / (truncationLevel k)^3 by positivity).trans
    (reciprocal_step hk)
  linarith only [h]

theorem step_le (hχ : 0 < χ) (hK : 0 < K) (hC : 0 < C) (hg : ∀ b, 0 ≤ g b) (hanti : Antitone g)
    (hn : 1 ≤ n) (hnk : n ≤ k) :
    2*K*(gain χ k)^2*(K^2+C) + gain χ k*K*(2*g (truncationLevel k)/truncationLevel k) ≤
      numerator K C g n * difference k := by
  let b := truncationLevel k
  let t := Real.sqrt (n : ℝ)
  have hb : 0 < b := truncationLevel_pos k
  have ht : 0 < t := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
  have htb : t ≤ b := by
    have hk : (n:ℝ) ≤ k := by exact_mod_cast hnk
    exact Real.sqrt_le_sqrt (by linarith)
  have ha := gain_pos hχ k
  have ha' : gain χ k ≤ 1/b^2 := by rw [show b^2 = _ from truncationLevel_sq k]; exact gain_le hχ k
  have hgb := hg b
  have hmul : 0 ≤ 2*g b/b := by positivity
  have hl : (K^2+C)/b + g b ≤ (K^2+C)/t + g t :=
    add_le_add (div_le_div_of_nonneg_left (by positivity) ht htb) (hanti htb)
  calc
    _ ≤ 2*K*(1/b^2)^2*(K^2+C) + (1/b^2)*K*(2*g b/b) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le ha' 2) (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' hK.le) hmul)
    _ = (2*K*((K^2+C)/b + g b)) * (1/b^3) := by field_simp
    _ ≤ (2*K*((K^2+C)/t + g t)) * (2 * difference k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (reciprocal_step (hn.trans hnk))
        (by positivity) (by have := hg t; positivity)
    _ = _ := by unfold numerator t; ring

theorem hasSum_differences {M : ℝ} (hm : 0 ≤ M) (hn : 1 ≤ n) :
    HasSum (fun k => if n ≤ k then M * difference k else 0) (M / Real.sqrt (n : ℝ)) := by
  let f (k : ℕ) := M / Real.sqrt ((max n k : ℕ) : ℝ)
  have hid (k : ℕ) : (if n ≤ k then M * difference k else 0) = f k - f (k+1) := by
    by_cases h : n ≤ k
    · simp only [ite_eq_left h,f,max_eq_right h,max_eq_right (h.trans (Nat.le_succ k)),
        difference,truncationLevel,Nat.cast_succ]
      ring
    · have h' : k+1 ≤ n := Nat.lt_of_not_ge h
      rw [ite_eq_right h]
      unfold f
      rw [max_eq_left (le_of_lt h'),max_eq_left h',sub_self]
  have hnn (k : ℕ) : 0 ≤ if n ≤ k then M * difference k else 0 := by
    split
    next h => exact mul_nonneg hm (difference_nonneg (hn.trans h))
    next => exact le_rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hr : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := M) |>.div_atTop hr).congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    unfold f
    rw [max_eq_right hk]
  have h0 : f 0 = M / Real.sqrt (n : ℝ) := by simp [f]
  have hlim := (tendsto_const_nhds (x := f 0)).sub hf
  rw [sub_zero,h0] at hlim
  refine hlim.congr' (.of_forall fun k => ?_)
  simp only [hid,Finset.sum_range_sub',h0]

end Remainder

end CQL.TransverseEscape
