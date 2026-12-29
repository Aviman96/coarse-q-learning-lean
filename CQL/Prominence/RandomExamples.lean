module

public import CQL.Prominence.RandomLimits
public import CQL.Prominence.RandomImplementation
public import CQL.Prominence.DeterministicOutcomes
import Mathlib.Tactic.FinCases

/-! December G.6. Both actual example families in the order high,
[medium,] low. In each example the unique LP allocation dominates every
feasible vector coordinate by coordinate. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence

def twoCut (M : Market 2) := (M.product 0 - M.outside) / (M.outside - M.product 1)
def threeCut (M : Market 3) :=
  (M.product 0 + M.product 1 - 2 * M.outside) / (M.outside - M.product 2)

def twoFamily (t : ℝ) : Rule 2 := ![1,clipFraction t]
def threeFamily (t : ℝ) : Rule 3 := ![1,1,clipFraction t]

def twoAllocation (M : Market 2) : Fin 2 → ℝ := ![1,twoCut M]
def threeAllocation (M : Market 3) : Fin 3 → ℝ := ![1,1,threeCut M]

theorem twoFamily_eq {t : ℝ} (ht : t ∈ Icc 0 1) : ruleVector (twoFamily t) = ![1,t] := by
  funext i
  fin_cases i <;> simp [ruleVector,twoFamily,clipFraction_val ht]

theorem threeFamily_eq {t : ℝ} (ht : t ∈ Icc 0 1) : ruleVector (threeFamily t) = ![1,1,t] := by
  funext i
  fin_cases i <;> simp [ruleVector,threeFamily,clipFraction_val ht]

namespace TwoSetup
variable {M : Market 2}

theorem cut_balance (h : TwoSetup M) :
    twoCut M * (M.outside - M.product 1) = M.product 0 - M.outside :=
  div_mul_cancel₀ _ (sub_pos.mpr h.low).ne'

theorem q_balance (h : TwoSetup M) :
    twoRate M * (M.competitor - M.product 1) = M.product 0 - M.competitor :=
  div_mul_cancel₀ _ (sub_pos.mpr (h.low.trans M.outside_lt_competitor)).ne'

theorem cut_mem (h : TwoSetup M) : twoCut M ∈ Ioo (twoRate M) 1 := by
  have hm := M.mean_lt_outside
  norm_num [mean,Fin.sum_univ_two] at hm
  have hq := (two_outcome h).rate_mem
  rw [twoCut]
  exact ⟨(lt_div_iff₀ (sub_pos.mpr h.low)).2 (by
    linarith [h.q_balance,mul_pos hq.1 (sub_pos.mpr M.outside_lt_competitor),M.outside_lt_competitor]),
    (div_lt_one (sub_pos.mpr h.low)).2 (by linarith)⟩

theorem cut_pos (h : TwoSetup M) : 0 < twoCut M :=
  (two_outcome h).rate_mem.1.trans h.cut_mem.1

theorem binding (h : TwoSetup M) : surplus M M.outside (twoAllocation M) = 0 := by
  norm_num [surplus,twoAllocation,Fin.sum_univ_two]
  linarith only [h.cut_balance]

theorem allocation (h : TwoSetup M) : UniqueRandomSales M (twoAllocation M) := by
  apply uniqueRandomSales_of_dominance M h.margin_pos
  · refine ⟨fun i => ?_,h.binding.ge⟩
    fin_cases i
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨h.cut_pos.le,h.cut_mem.2.le⟩
  intro x hx i
  fin_cases i
  · exact (hx.1 0).2
  change x 1 ≤ twoCut M
  have hs := hx.2
  rw [surplus,Fin.sum_univ_two] at hs
  have hi := M.outside_lt_competitor.trans h.high
  exact (le_div_iff₀ (sub_pos.mpr h.low)).2 (by
    linarith only [hs,mul_le_mul_of_nonneg_left (hx.1 0).2 (sub_nonneg.mpr hi.le)])

theorem random_value (h : TwoSetup M) :
    randomValue M = (M.margin 0 + twoCut M * M.margin 1) / 2 := by
  rw [← h.allocation.optimal]
  norm_num [profit,mean,Fin.sum_univ_two,twoAllocation,mul_comm]

theorem strict_gain (h : TwoSetup M) (P : Finset (Fin 2)) : deterministicProfit M P < randomValue M :=
  random_nonattainment M h.margin_pos (deterministicRule P)

theorem sequence_limits (h : TwoSetup M) (p : ℕ → Rule 2)
    (hp : Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M))) :
    CoarseConvergence M p atTop (twoAllocation M) :=
  binding_outcomes M h.allocation.feasible.1 h.binding 0 rfl (h.allocation.converges p hp)

end TwoSetup

namespace ThreeSetup
variable {M : Market 3}

theorem cut_balance (h : ThreeSetup M) :
    threeCut M * (M.outside - M.product 2) = M.product 0 + M.product 1 - 2 * M.outside :=
  div_mul_cancel₀ _ (sub_pos.mpr h.low).ne'

theorem q_balance (h : ThreeSetup M) :
    threeRate M * (2*M.competitor - M.product 1 - M.product 2) = M.product 0 - M.competitor :=
  div_mul_cancel₀ _ (show 0 < 2*M.competitor - M.product 1 - M.product 2 by
    linarith [h.medium_lt,h.low,M.outside_lt_competitor]).ne'

theorem cut_mem (h : ThreeSetup M) : threeCut M ∈ Ioo (threeRate M) 1 := by
  have hm := M.mean_lt_outside
  norm_num [mean,Fin.sum_univ_three] at hm
  have hq := (three_outcome h).rate_mem
  rw [threeCut]
  refine ⟨(lt_div_iff₀ (sub_pos.mpr h.low)).2 ?_,(div_lt_one (sub_pos.mpr h.low)).2 (by linarith)⟩
  linarith only [h.q_balance,M.outside_lt_competitor,h.medium,
    mul_pos hq.1 (sub_pos.mpr M.outside_lt_competitor),mul_pos hq.1 (sub_pos.mpr h.medium_lt)]

theorem cut_pos (h : ThreeSetup M) : 0 < threeCut M :=
  (three_outcome h).rate_mem.1.trans h.cut_mem.1

theorem binding (h : ThreeSetup M) : surplus M M.outside (threeAllocation M) = 0 := by
  norm_num [surplus,threeAllocation,Fin.sum_univ_three]
  linarith only [h.cut_balance]

theorem allocation (h : ThreeSetup M) : UniqueRandomSales M (threeAllocation M) := by
  apply uniqueRandomSales_of_dominance M h.margin_pos
  · refine ⟨fun i => ?_,h.binding.ge⟩
    fin_cases i
    · exact ⟨zero_le_one,le_rfl⟩
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨h.cut_pos.le,h.cut_mem.2.le⟩
  intro x hx i
  fin_cases i
  · exact (hx.1 0).2
  · exact (hx.1 1).2
  change x 2 ≤ threeCut M
  have hs := hx.2
  rw [surplus,Fin.sum_univ_three] at hs
  have hi := M.outside_lt_competitor.trans h.high
  exact (le_div_iff₀ (sub_pos.mpr h.low)).2 (by
    linarith only [hs,mul_le_mul_of_nonneg_left (hx.1 0).2 (sub_nonneg.mpr hi.le),
      mul_le_mul_of_nonneg_left (hx.1 1).2 (sub_nonneg.mpr h.medium.le)])

theorem random_value (h : ThreeSetup M) :
    randomValue M = (M.margin 0 + M.margin 1 + threeCut M * M.margin 2) / 3 := by
  rw [← h.allocation.optimal]
  norm_num [profit,mean,Fin.sum_univ_three,threeAllocation,mul_comm]

theorem strict_gain (h : ThreeSetup M) (P : Finset (Fin 3)) : deterministicProfit M P < randomValue M :=
  random_nonattainment M h.margin_pos (deterministicRule P)

theorem sequence_limits (h : ThreeSetup M) (p : ℕ → Rule 3)
    (hp : Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M))) :
    CoarseConvergence M p atTop (threeAllocation M) :=
  binding_outcomes M h.allocation.feasible.1 h.binding 0 rfl (h.allocation.converges p hp)

end ThreeSetup

theorem twoAllocation_mean (M : Market 2) : mean (twoAllocation M) = (1 + twoCut M) / 2 := by
  norm_num [twoAllocation,mean,Fin.sum_univ_two]

theorem threeAllocation_mean (M : Market 3) : mean (threeAllocation M) = (2 + threeCut M) / 3 := by
  norm_num [threeAllocation,mean,Fin.sum_univ_three]

end CQL.Prominence
