module

public import CQL.PolicyLaws.Example
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dependence of a sparse improvement on share and evaluation

December 24, G.12 and the paragraph at lines 8525–8530. The two
moment constraints leave only a line segment. The original rule is
interior, and the two endpoints exhaust its sparse replacements.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence.PolicyLaw

def other : Rule 3 := ![⟨7/10, by norm_num⟩, ⟨9/20, by norm_num⟩, 0]

/-- Exactly the conditions on a replacement in G.12(i) for this input. -/
def Improves (share : ℝ) (e : Evaluation) (p : Rule 3) : Prop :=
  fractionalCount p ≤ 2 ∧ Preserved market (equilibriumBranch market) initial p ∧
  populationProfit market (equilibriumBranch market) share e initial ≤
    populationProfit market (equilibriumBranch market) share e p

theorem other_preserved :
    fractionalCount other ≤ 2 ∧ Preserved market (equilibriumBranch market) initial other := by
  constructor
  · have hs : fractionalCoordinates (ruleVector other) ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      fin_cases i <;> norm_num [other, ruleVector] at *
    exact (Finset.card_le_card hs).trans (by decide)
  · apply preserved_of_moments (equilibriumBranch_isBranch market) <;>
      norm_num [frequency, promotedMass, market, initial, other, mean, Fin.sum_univ_three]

theorem sparse_endpoints {p : Rule 3} (hc : fractionalCount p ≤ 2)
    (ht : frequency p = frequency initial) (hu : promotedMass market p = promotedMass market initial) :
    p = sparse ∨ p = other := by
  norm_num [frequency, promotedMass, market, initial, mean, Fin.sum_univ_three] at ht hu
  by_cases h : (p 0 : ℝ) = 1
  · left
    funext i
    apply Subtype.ext
    fin_cases i
    · exact h
    · norm_num [sparse]
      linarith
    · norm_num [sparse]
      linarith
  by_cases h' : (p 2 : ℝ) = 0
  · right
    funext i
    apply Subtype.ext
    fin_cases i
    · norm_num [other]
      linarith
    · norm_num [other]
      linarith
    · exact h'
  have h₀ := lt_of_le_of_ne (p 0).property.2 h
  have h₂ := lt_of_le_of_ne (p 2).property.1 (Ne.symm h')
  have hall : fractionalCoordinates (ruleVector p) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases i
    · exact ⟨show 0 < (p 0 : ℝ) from by linarith, h₀⟩
    · change 0 < (p 1 : ℝ) ∧ (p 1 : ℝ) < 1
      constructor <;> linarith
    · exact ⟨h₂, show (p 2 : ℝ) < 1 from by linarith⟩
  simp [fractionalCount, hall] at hc

/-- At zero sensitivity every type has the same purchase probabilities. -/
theorem zero_differences (v : BranchFamily 3) (share : ℝ) :
    populationProfit market v share (some 0) sparse - populationProfit market v share (some 0) initial =
      1/720 ∧
    populationProfit market v share (some 0) other - populationProfit market v share (some 0) initial =
      -(1/360) := by
  constructor <;>
    norm_num [populationProfit, coarseRates, fineSales, fineRates, promotedRate,
      competitiveRate, fullDenom, expValue, profit, sales, market, initial, sparse, other,
      mean, Fin.sum_univ_three] <;> ring

/-- The limiting slopes have opposite signs on either side of the tie. -/
theorem limit_differences (v : BranchFamily 3) (share : ℝ) :
    populationProfit market v share none sparse - populationProfit market v share none initial =
      (203 * share - 185) / 2220 ∧
    populationProfit market v share none other - populationProfit market v share none initial =
      (185 - 203 * share) / 1110 := by
  constructor <;>
    norm_num [populationProfit, coarseRates, fineSales, fineRates, fineLimitRate, profit, sales,
      limitRates, mixingRate, promotedMean, competitiveMean, promotedMass, frequency, mean,
      market, initial, sparse, other, Fin.sum_univ_three] <;> ring

theorem improves_zero_iff (share : ℝ) (p : Rule 3) :
    Improves share (some 0) p ↔ p = sparse := by
  obtain ⟨hs,ho⟩ := zero_differences (equilibriumBranch market) share
  constructor
  · rintro ⟨hc,hp,hle⟩
    rcases sparse_endpoints hc hp.1 hp.2.1 with h | rfl
    · exact h
    · linarith
  · rintro rfl
    exact ⟨(changed_welfare_with_greater_profit (equilibriumBranch market)).1, preserved, by linarith⟩

theorem improves_limit_iff (share : ℝ) (p : Rule 3) :
    Improves share none p ↔
      (p = sparse ∧ 185/203 ≤ share) ∨ (p = other ∧ share ≤ 185/203) := by
  obtain ⟨hs,ho⟩ := limit_differences (equilibriumBranch market) share
  constructor
  · rintro ⟨hc,hp,hle⟩
    rcases sparse_endpoints hc hp.1 hp.2.1 with rfl | rfl
    · exact .inl ⟨rfl, by linarith⟩
    · exact .inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨(changed_welfare_with_greater_profit (equilibriumBranch market)).1, preserved, by linarith⟩
    · exact ⟨other_preserved.1, other_preserved.2, by linarith⟩

/-- One fixed mixed share requires different endpoints for two evaluations.
One fixed evaluation requires different endpoints for two mixed shares. -/
theorem must_vary :
    (¬ ∃ p, Improves (1/2) (some 0) p ∧ Improves (1/2) none p) ∧
    (¬ ∃ p, Improves (11/12) none p ∧ Improves (1/2) none p) := by
  have hne : sparse ≠ other := by
    intro he
    have := congrArg (fun p : Rule 3 => (p 2 : ℝ)) he
    norm_num [sparse, other] at this
  simp only [improves_zero_iff, improves_limit_iff]
  norm_num [hne]

/-- The same endpoint works for all-coarse consumers at every evaluation. -/
theorem simultaneous : ∀ e, Improves 1 e sparse := by
  obtain ⟨p,hc,hp,h⟩ := all_coarse_simultaneous (equilibriumBranch_isBranch market) initial
  have he := (improves_zero_iff 1 p).mp ⟨hc,hp,h (some 0)⟩
  subst p
  exact fun e => ⟨hc,hp,h e⟩

/-- A deterministic rule satisfying G.12(ii) strictly improves the same
mixed profit while changing both frequency and population welfare. -/
theorem without_frequency (v : BranchFamily 3) :
    let p : Rule 3 := ![0, 1, 0]
    fractionalCount p = 0 ∧ frequency p - frequency initial = -(1/20) ∧
    populationProfit market v (11/12) none p - populationProfit market v (11/12) none initial =
      61/740 ∧
    populationLimitWelfare market p (11/12) - populationLimitWelfare market initial (11/12) =
      -(13/40) := by
  dsimp only
  constructor
  · rw [fractionalCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i
    fin_cases i <;> norm_num [fractionalCoordinates, ruleVector]
  · norm_num [populationProfit, populationLimitWelfare, fineLimitWelfare,
      coarseRates, fineSales, fineRates, fineLimitRate, profit, Prominence.welfare,
      limitSales, limitCompetitor, limitOutside, limitRates, mixingRate, sales, promotedMean,
      competitiveMean, promotedMass, frequency, mean, market, initial, Fin.sum_univ_three]

end CQL.Prominence.PolicyLaw
