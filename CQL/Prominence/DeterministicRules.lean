module

public import CQL.Prominence.FixedRule
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic prominence rules

Appendix G, (G.10)–(G.14), pp. 107–108 and main §4.1, pp. 31–33.
The objective evaluates the finite-sensitivity equilibrium branch of each fixed
promoted subset before comparing policies.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.Prominence

variable {J : ℕ}

def deterministicRule (P : Finset (Fin J)) : Rule J := fun i =>
  if i ∈ P then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

@[simp] theorem coe_deterministicRule (P : Finset (Fin J)) (i : Fin J) :
    (deterministicRule P i : ℝ) = if i ∈ P then 1 else 0 := by
  by_cases h : i ∈ P <;> simp [deterministicRule, h]

/-- Every binary-valued rule has exactly one promoted subset. -/
theorem deterministicRule_iff (τ : Rule J) :
    (∀ i, (τ i : ℝ) = 0 ∨ (τ i : ℝ) = 1) ↔ ∃! P, τ = deterministicRule P := by
  classical
  constructor
  · intro h
    refine ⟨Finset.univ.filter (fun i => (τ i : ℝ) = 1), ?_, ?_⟩
    · funext i
      apply Subtype.ext
      rcases h i with hi | hi <;> simp only [coe_deterministicRule, Finset.mem_filter,
        Finset.mem_univ, true_and, hi, zero_ne_one, ite_false, ite_true]
    · intro Q hQ
      ext i
      simp [hQ]
  · rintro ⟨P, rfl, _⟩ i
    by_cases h : i ∈ P <;> simp [h]

@[simp] theorem frequency_deterministicRule (P : Finset (Fin J)) :
    frequency (deterministicRule P) = (P.card : ℝ) / J := by
  simp [frequency, mean]

theorem promotedMean_deterministicRule (M : Market J) (P : Finset (Fin J)) :
    promotedMean M (deterministicRule P) = (∑ i ∈ P, M.product i) / P.card := by
  simp [promotedMean, promotedMass, mean, ite_mul, div_div_div_cancel_right₀ M.card_pos.ne']

def deterministicProfit (M : Market J) (P : Finset (Fin J)) : ℝ :=
  profit M (limitSales M (deterministicRule P))

def deterministicWelfare (M : Market J) (P : Finset (Fin J)) : ℝ :=
  let τ := deterministicRule P
  welfare M (limitSales M τ) (limitCompetitor M τ) (limitOutside M τ)

/-- The G.2 limits of the finite-β equilibrium sales and payoffs at a fixed subset. -/
theorem deterministicRule_limits (M : Market J) (P : Finset (Fin J)) :
    let τ := deterministicRule P
    let v := equilibriumBranch M τ
    Tendsto (fun β => finiteSales M τ β (v β)) atTop (𝓝 (limitSales M τ)) ∧
    Tendsto (fun β => profit M (finiteSales M τ β (v β))) atTop (𝓝 (deterministicProfit M P)) ∧
    Tendsto (fun β => welfare M (finiteSales M τ β (v β))
      (competitorShare M τ β (v β)) (outsideShare M τ β (v β))) atTop (𝓝 (deterministicWelfare M P)) :=
  let hv := equilibriumBranch_isBranch M (deterministicRule P)
  ⟨hv.sales_tendsto, hv.profit_tendsto, hv.welfare_tendsto⟩

def PrimaryOptimum (f : Finset (Fin J) → ℝ) (P : Finset (Fin J)) : Prop :=
  ∀ Q, f Q ≤ f P

def StrictOptimum (f : Finset (Fin J) → ℝ) (P : Finset (Fin J)) : Prop :=
  ∀ Q, Q ≠ P → f Q < f P

def LeastProminenceOptimum (f : Finset (Fin J) → ℝ) (P : Finset (Fin J)) : Prop :=
  PrimaryOptimum f P ∧ ∀ Q, PrimaryOptimum f Q →
    frequency (deterministicRule P) ≤ frequency (deterministicRule Q)

structure TwoSetup (M : Market 2) : Prop where
  high : M.competitor < M.product 0
  low : M.product 1 < M.outside
  margin_pos : ∀ i, 0 < M.margin i

structure ThreeSetup (M : Market 3) : Prop where
  high : M.competitor < M.product 0
  medium : M.outside < M.product 1
  medium_lt : M.product 1 < M.competitor
  low : M.product 2 < M.outside
  pair_le : (M.product 0 + M.product 1) / 2 ≤ M.competitor
  margin_pos : ∀ i, 0 < M.margin i

def twoRate (M : Market 2) : ℝ :=
  (M.product 0 - M.competitor) / (M.competitor - M.product 1)

def threeRate (M : Market 3) : ℝ :=
  (M.product 0 - M.competitor) / (2 * M.competitor - M.product 1 - M.product 2)

theorem limitSales_endpoint {M : Market J} {τ : Rule J}
    (h : frequency τ = 0 ∨ frequency τ = 1) : limitSales M τ = 0 := by
  funext i
  simp [limitSales, limitRates, h, sales]

theorem limitSales_of_promotedMean_lt {M : Market J} {τ : Rule J}
    (ha : promotedMean M τ < M.outside) : limitSales M τ = 0 := by
  by_cases h : frequency τ = 0 ∨ frequency τ = 1
  · exact limitSales_endpoint h
  funext i
  simp [limitSales, limitRates, h, ha, sales]

theorem limitRates_of_promotedMean_gt {M : Market J} {τ : Rule J}
    (hT : 0 < frequency τ) (hT' : frequency τ < 1) (ha : M.competitor < promotedMean M τ) :
    limitRates M τ = ⟨M.competitor, 1, mixingRate M τ⟩ := by
  have ho := M.outside_lt_competitor.trans ha
  simp [limitRates, hT.ne', hT'.ne, ho.not_gt, ho.ne', ha.not_ge]

theorem limitRates_of_promotedMean_le {M : Market J} {τ : Rule J}
    (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ho : M.outside < promotedMean M τ) (hc : promotedMean M τ ≤ M.competitor) :
    limitRates M τ = ⟨promotedMean M τ, 1, 0⟩ := by
  simp [limitRates, hT.ne', hT'.ne, ho.not_gt, ho.ne', hc]

@[simp] theorem deterministicWelfare_empty (M : Market J) : deterministicWelfare M ∅ = M.competitor := by
  have h : frequency (deterministicRule (∅ : Finset (Fin J))) = 0 := by simp
  simp [deterministicWelfare, limitSales_endpoint (Or.inl h), limitCompetitor, limitOutside,
    limitRates, h, welfare, mean]

end CQL.Prominence
