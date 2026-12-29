module

public import CQL.Prominence.DeterministicRules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complete-information deterministic prominence

Appendix G, lines 4616–4620 and 4702–4709, pp. 107–108. In the strictly
ordered two- and three-state examples the informed consumer compares the
state payoff with the best available alternative.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence
variable {J : ℕ}

def informedSales (M : Market J) (P : Finset (Fin J)) (i : Fin J) : ℝ :=
  if (if i ∈ P then M.outside else M.competitor) < M.product i then 1 else 0

def informedProfit (M : Market J) (P : Finset (Fin J)) : ℝ :=
  mean fun i => if (if i ∈ P then M.outside else M.competitor) < M.product i then M.margin i else 0

theorem informedProfit_eq (M : Market J) (P : Finset (Fin J)) :
    informedProfit M P = profit M (informedSales M P) := by
  simp [informedProfit, profit, informedSales, mul_ite]

private theorem informed_high {M : Market J} (P : Finset (Fin J)) {i : Fin J}
    (h : M.competitor < M.product i) : informedSales M P i = 1 := by
  by_cases hp : i ∈ P <;> simp [informedSales, hp, h, M.outside_lt_competitor.trans h]

private theorem informed_low {M : Market J} (P : Finset (Fin J)) {i : Fin J}
    (h : M.product i < M.outside) : informedSales M P i = 0 := by
  by_cases hp : i ∈ P <;>
    simp [informedSales, hp, h.not_gt, (h.trans M.outside_lt_competitor).not_gt]

theorem two_informed_sales {M : Market 2} (h : TwoSetup M) (P : Finset (Fin 2)) :
    informedSales M P = ![1, 0] := by
  funext i
  fin_cases i
  · exact informed_high P h.high
  · exact informed_low P h.low

theorem two_informed_profit {M : Market 2} (h : TwoSetup M) (P : Finset (Fin 2)) :
    informedProfit M P = M.margin 0 / 2 := by
  rw [informedProfit_eq, two_informed_sales h]
  simp [profit, mean, Fin.sum_univ_succ]

theorem two_informed_selected {M : Market 2} (h : TwoSetup M) (Q : Finset (Fin 2)) :
    LeastProminenceOptimum (informedProfit M) Q ↔ Q = ∅ := by
  have hp (P : Finset (Fin 2)) : PrimaryOptimum (informedProfit M) P := by
    intro A
    simp only [two_informed_profit h, le_refl]
  constructor
  · intro hQ
    have hf := hQ.2 ∅ (hp ∅)
    simp at hf
    have hz : (Q.card : ℝ) ≤ 0 := by linarith only [hf]
    have hn : Q.card ≤ 0 := by exact_mod_cast hz
    simpa using hn
  · rintro rfl
    exact ⟨hp _, fun P _ => by simpa only [frequency_deterministicRule, Finset.card_empty,
      Nat.cast_zero, zero_div] using (frequency_nonneg (deterministicRule P))⟩

theorem three_informed_sales {M : Market 3} (h : ThreeSetup M) (P : Finset (Fin 3)) :
    informedSales M P = ![1, if 1 ∈ P then 1 else 0, 0] := by
  funext i
  fin_cases i
  · exact informed_high P h.high
  · by_cases hp : (1 : Fin 3) ∈ P <;> simp [informedSales, hp, h.medium, h.medium_lt.not_gt]
  · exact informed_low P h.low

theorem three_informed_profit {M : Market 3} (h : ThreeSetup M) (P : Finset (Fin 3)) :
    informedProfit M P = (M.margin 0 + if 1 ∈ P then M.margin 1 else 0) / 3 := by
  rw [informedProfit_eq, three_informed_sales h]
  by_cases hp : (1 : Fin 3) ∈ P <;> simp [hp, profit, mean, Fin.sum_univ_succ]

theorem three_informed_primary {M : Market 3} (h : ThreeSetup M) (P : Finset (Fin 3)) :
    PrimaryOptimum (informedProfit M) P ↔ 1 ∈ P := by
  constructor
  · intro hm
    by_contra hP
    have hp := hm {(1 : Fin 3)}
    simp [three_informed_profit h, hP] at hp
    linarith [h.margin_pos 1]
  · intro hP Q
    by_cases hQ : (1 : Fin 3) ∈ Q
    · simp [three_informed_profit h, hP, hQ]
    · simp [three_informed_profit h, hP, hQ]
      linarith [h.margin_pos 1]

theorem three_informed_selected {M : Market 3} (h : ThreeSetup M) (P : Finset (Fin 3)) :
    LeastProminenceOptimum (informedProfit M) P ↔ P = {1} := by
  constructor
  · rintro ⟨hP, hmin⟩
    have hm := (three_informed_primary h P).1 hP
    have hf := hmin {1} ((three_informed_primary h _).2 (by simp))
    norm_num at hf
    have hc : (P.card : ℝ) ≤ 1 := by linarith only [hf]
    have hn : P.card ≤ 1 := by exact_mod_cast hc
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm) (by simpa using hn)).symm
  · rintro rfl
    refine ⟨(three_informed_primary h _).2 (by simp), fun Q hQ => ?_⟩
    have hm := (three_informed_primary h Q).1 hQ
    have hcard : 1 ≤ Q.card := Finset.card_pos.mpr ⟨_, hm⟩
    have hc : (1 : ℝ) ≤ Q.card := by exact_mod_cast hcard
    norm_num
    linarith only [hc]

end CQL.Prominence
