module

public import CQL.Avoidance.EulerWindow
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The harmonic gain with the full prior mass

December 24, Appendix A, lines 2562 and 2628–2643.
On the doubled interval the gain sum is bounded. For sufficiently
late starts each gain in that interval is at least `1/(3n)`. On a
perpetual path the total gain from any fixed date diverges.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {χ : ℝ} {n k : ℕ}

def gain (χ : ℝ) (k : ℕ) := 1 / (χ + (k:ℝ) + 1)

theorem gain_pos (hχ : 0 < χ) (k : ℕ) : 0 < gain χ k := by
  unfold gain
  positivity

theorem gain_le (hχ : 0 < χ) (k : ℕ) : gain χ k ≤ 1 / ((k:ℝ)+1) := by
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem gain_lower (hχ : 0 < χ) (hn : χ ≤ n) (hk : k < 2*n) :
    1/(3*(n:ℝ)) ≤ gain χ k := by
  have hp := hχ.trans_le hn
  have he : (k : ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem gain_window (hχ : 0 < χ) (hn : 1 ≤ n) (hk : k ≤ 2*n) :
    ∑ i ∈ Finset.Ico n k, gain χ i ≤ 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl (i : ℕ) (hi : i ∈ Finset.Ico n k) : gain χ i ≤ 1 / (n:ℝ) := by
    have hu : (n:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    exact (gain_le hχ i).trans (one_div_le_one_div_of_le hp (by linarith))
  refine (Finset.sum_le_sum hl).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact (div_le_one hp).mpr (by exact_mod_cast (show k - n ≤ n by omega))

theorem gain_diverges (hχ : 0 < χ) (n : ℕ) :
    Tendsto (fun k => ∑ i ∈ Finset.Ico n k, gain χ i) atTop atTop := by
  have h : Tendsto (fun k => ∑ i ∈ Finset.range k, gain χ i) atTop atTop := by
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun i => (gain_pos hχ i).le)).mp ?_
    intro hs
    have hu : Summable (fun k : ℕ => 1/|(k:ℝ)+(χ+1)| ^ (1:ℝ)) :=
      hs.congr fun k => by rw [Real.rpow_one, abs_of_pos (by positivity), gain]; ring
    exact (lt_irrefl (1:ℝ)) ((Real.summable_one_div_nat_add_rpow _ _).1 hu)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop n, h.eventually (eventually_ge_atTop
    ((∑ i ∈ Finset.range n, gain χ i) + b))] with k hk hb
  rw [← Finset.sum_range_add_sum_Ico (gain χ) hk] at hb
  exact le_of_add_le_add_left hb

end CQL.TransverseEscape
