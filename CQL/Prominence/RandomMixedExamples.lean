module

public import CQL.Prominence.RandomExamples
public import CQL.Prominence.RandomPopulation
import Mathlib.Tactic.FinCases

/-! December G.8. Type-specific choices, all-fine selectors, and values.
The stationary rules in both populations are identical. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def mixedDet (M : Market J) (s : Fraction) (P : Finset (Fin J)) :=
  mixedProfit M s (deterministicRule P)

theorem mixedDet_eq (M : Market J) (s : Fraction) (P : Finset (Fin J)) :
    mixedDet M s P = (s:ℝ) * deterministicProfit M P + (1-(s:ℝ)) * fineProfit M (deterministicRule P) := rfl

theorem fine_high_rate (M : Market J) (i : Fin J) (h : M.competitor < M.product i) :
    fineRates M i none = (1,1) := by
  simp [fineRates,fineLimitRate,h,M.outside_lt_competitor.trans h]

theorem fine_low_rate (M : Market J) (i : Fin J) (h : M.product i < M.outside) :
    fineRates M i none = (0,0) := by
  have hc := h.trans M.outside_lt_competitor
  simp [fineRates,fineLimitRate,h.not_gt,h.ne',hc.not_gt,hc.ne']

theorem fine_middle_rate (M : Market J) (i : Fin J) (ho : M.outside < M.product i)
    (hc : M.product i < M.competitor) : fineRates M i none = (1,0) := by
  simp [fineRates,fineLimitRate,ho,hc.not_gt,hc.ne']

theorem fine_deterministic_selected (M : Market J) (P : Finset (Fin J))
    (eq : fineSelector M = deterministicRule P) (Q : Finset (Fin J)) :
    LeastProminenceOptimum (mixedDet M 0) Q ↔ Q = P := by
  have val := fineSelector_optimal M
  rw [eq] at val
  have same (R) : mixedDet M 0 R = fineProfit M (deterministicRule R) := by rw [mixedDet,mixedProfit_zero]
  have opt : PrimaryOptimum (mixedDet M 0) P := fun R =>
    by rw [same,same,val]; exact fineProfit_le M _
  have compare (R) (hr : PrimaryOptimum (mixedDet M 0) R) (ne : R ≠ P) :
      frequency (deterministicRule P) < frequency (deterministicRule R) := by
    have neq : deterministicRule R ≠ fineSelector M := by
      intro he
      rw [eq] at he
      apply ne
      ext i
      have hi := congrArg (fun p : Rule J => (p i : ℝ)) he
      by_cases h : i ∈ R <;> by_cases k : i ∈ P <;> simp [h,k] at hi ⊢
    have pr := hr P
    rw [same,same,val] at pr
    exact eq ▸ fineSelector_unique M (le_antisymm (fineProfit_le M _) pr) neq
  constructor
  · intro h
    exact by_contra fun ne => (compare Q h.1 ne).not_ge (h.2 _ opt)
  rintro rfl
  refine ⟨opt,fun R hr => ?_⟩
  rcases eq_or_ne R Q with rfl|ne
  · exact le_rfl
  exact (compare R hr ne).le

namespace TwoSetup
variable {M : Market 2}

theorem fine_profit (h : TwoSetup M) (p : Rule 2) : fineProfit M p = M.margin 0 / 2 := by
  simp only [fineProfit,profit,mean,Fin.sum_univ_two,fineSales,sales,
    fine_high_rate M 0 h.high,fine_low_rate M 1 h.low]
  norm_num

theorem fine_value (h : TwoSetup M) : fineValue M = M.margin 0 / 2 :=
  (fineSelector_optimal M).symm.trans (h.fine_profit _)

theorem fine_policy (h : TwoSetup M) : fineSelector M = deterministicRule ∅ := by
  funext i
  apply Subtype.ext
  fin_cases i <;> simp [fineSelector,h.high.not_ge,h.low.not_ge]

theorem mixed_value (h : TwoSetup M) (s : Fraction) :
    mixedValue M s = (M.margin 0 + (s:ℝ) * twoCut M * M.margin 1)/2 := by
  rw [mixedValue,h.random_value,h.fine_value]
  ring

theorem mixed_deterministic (h : TwoSetup M) (s : Fraction) (hs : 0 < (s:ℝ)) :
    StrictOptimum (mixedDet M s) {0} ∧
    mixedDet M s {0} = (M.margin 0 + (s:ℝ)*twoRate M*M.margin 1)/2 := by
  constructor
  · intro Q hQ
    rw [mixedDet_eq,mixedDet_eq,h.fine_profit,h.fine_profit]
    exact add_lt_add_left (mul_lt_mul_of_pos_left ((two_outcome h).strict Q hQ) hs) _
  rw [mixedDet_eq,(two_outcome h).profit_high,h.fine_profit]
  ring

theorem mixed_randomized (h : TwoSetup M) (s : Fraction) (hs : 0 < (s:ℝ)) :
    IsLUB (range (mixedProfit M s)) ((M.margin 0 + (s:ℝ)*twoCut M*M.margin 1)/2) ∧
    ∀ Q, mixedDet M s Q < (M.margin 0 + (s:ℝ)*twoCut M*M.margin 1)/2 := by
  rw [← h.mixed_value]
  exact ⟨mixed_value_lub M s,fun Q => mixed_nonattainment M s hs h.margin_pos (deterministicRule Q)⟩

end TwoSetup

namespace ThreeSetup
variable {M : Market 3}

theorem fine_profit (h : ThreeSetup M) (p : Rule 3) :
    fineProfit M p = (M.margin 0 + (p 1 : ℝ) * M.margin 1) / 3 := by
  simp only [fineProfit,profit,mean,Fin.sum_univ_three,fineSales,sales,
    fine_high_rate M 0 h.high,fine_middle_rate M 1 h.medium h.medium_lt,fine_low_rate M 2 h.low]
  norm_num
  ring

theorem fine_policy (h : ThreeSetup M) : fineSelector M = deterministicRule {1} := by
  funext i
  apply Subtype.ext
  fin_cases i <;> norm_num [fineSelector,h.high.not_ge,h.low.not_ge,h.margin_pos 1,h.medium.le,h.medium_lt.le]

theorem fine_value (h : ThreeSetup M) : fineValue M = (M.margin 0 + M.margin 1) / 3 := by
  rw [← fineSelector_optimal M,h.fine_policy,h.fine_profit]
  simp

theorem mixed_value (h : ThreeSetup M) (s : Fraction) :
    mixedValue M s = (M.margin 0 + M.margin 1 + (s:ℝ)*threeCut M*M.margin 2)/3 := by
  rw [mixedValue,h.random_value,h.fine_value]
  ring

theorem mixed_randomized (h : ThreeSetup M) (s : Fraction) (hs : 0 < (s:ℝ)) :
    IsLUB (range (mixedProfit M s)) ((M.margin 0 + M.margin 1 + (s:ℝ)*threeCut M*M.margin 2)/3) ∧
    ∀ Q, mixedDet M s Q < (M.margin 0 + M.margin 1 + (s:ℝ)*threeCut M*M.margin 2)/3 := by
  rw [← h.mixed_value]
  exact ⟨mixed_value_lub M s,fun Q => mixed_nonattainment M s hs h.margin_pos (deterministicRule Q)⟩

theorem mixed_candidates (h : ThreeSetup M) (s : Fraction) :
    mixedDet M s {0} = (M.margin 0 + (s:ℝ)*threeRate M*(M.margin 1 + M.margin 2))/3 ∧
    mixedDet M s {0,1} = (M.margin 0 + M.margin 1)/3 := by
  rw [mixedDet_eq,mixedDet_eq,(three_outcome h).profit_high,(three_outcome h).profit_pair,
    h.fine_profit,h.fine_profit]
  norm_num
  constructor <;> ring

end ThreeSetup
end CQL.Prominence
