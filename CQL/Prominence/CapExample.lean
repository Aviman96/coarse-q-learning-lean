module

public import CQL.Prominence.SalesClosure
public import CQL.Prominence.SparseOptima

/-! The three-state cap example of Proposition G.11, (G.38)–(G.44),
November appendix pp. 119–122. The vectors in the two linear programs are sales. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CapExample

def market : Market 3 where
  product := ![601/500,4/5,1/5]
  margin := ![1/1000,1/1000,1]
  outside := 1
  competitor := 11/10
  mean_lt_outside := by norm_num [mean, Fin.sum_univ_three]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0,by norm_num⟩
  margin_nonneg i := by fin_cases i <;> norm_num

def effectiveCap (ρ : ℝ) : ℝ := min ρ (167/400)
def optimalSales (ρ : ℝ) : Fin 3 → ℝ := ![400 * effectiveCap ρ / 167, 0, 101 * effectiveCap ρ / 167]
def optimum (ρ : ℝ) : ℝ := 169/835 * effectiveCap ρ
def competitiveValue (ρ : ℝ) : ℝ := min (343/3340 * ρ) (343/9000)

theorem mean_three (d : Fin 3 → ℝ) : mean d = (d 0 + d 1 + d 2)/3 := by
  simp [mean,Fin.sum_univ_three]

theorem outside_surplus (d : Fin 3 → ℝ) :
    surplus market market.outside d = 101/500 * d 0 - 1/5 * d 1 - 4/5 * d 2 := by
  norm_num [surplus,market,Fin.sum_univ_three]
  ring

theorem competitor_surplus (d : Fin 3 → ℝ) :
    surplus market market.competitor d = 51/500 * d 0 - 3/10 * d 1 - 9/10 * d 2 := by
  norm_num [surplus,market,Fin.sum_univ_three]
  ring

theorem profit_three (d : Fin 3 → ℝ) :
    profit market d = ((d 0 + d 1)/1000 + d 2)/3 := by
  norm_num [profit,mean,market,Fin.sum_univ_three]
  ring

/-- The first program has the unique solution (G.40). This upper bound and the
equality characterization hold even after dropping its upper surplus restriction. -/
theorem first_program (ρ : ℝ) (d : Fin 3 → ℝ) (hx : d 0 ≤ 1) (hy : 0 ≤ d 1)
    (hc : mean d ≤ ρ) (hD : 0 ≤ surplus market market.outside d) :
    profit market d ≤ optimum ρ ∧ (profit market d = optimum ρ → d = optimalSales ρ) := by
  rw [mean_three] at hc
  rw [outside_surplus] at hD
  rw [profit_three]
  by_cases hr : ρ ≤ 167/400
  · simp only [optimum,effectiveCap,min_eq_left hr]
    refine ⟨by linarith,fun he => ?_⟩
    funext i
    fin_cases i <;> norm_num [optimalSales,effectiveCap,min_eq_left hr] <;> linarith
  · simp only [optimum,effectiveCap,min_eq_right (le_of_not_ge hr)]
    refine ⟨by linarith,fun he => ?_⟩
    funext i
    fin_cases i <;> norm_num [optimalSales,effectiveCap,min_eq_right (le_of_not_ge hr)] <;> linarith

/-- On the competitor face the cap can be met using a baseline purchase rate.
The resulting second-program objective satisfies both bounds in (G.44). -/
theorem competitive_bound (ρ : Fraction) (d : Fin 3 → ℝ) (hd : d ∈ feasibleSales market)
    (hC : surplus market market.competitor d = 0) (ht : minimumFrequency market d ≤ ρ) :
    profit market d ≤ competitiveValue ρ := by
  let q := minSale market d
  have hq : 0 ≤ q := le_minSale market d fun i => (hd.1 i).1
  have hqy : q ≤ d 1 := minSale_le market d 1
  have hcap : mean d - q ≤ (ρ : ℝ) * (1-q) := by
    exact (div_le_iff₀ (sub_pos.mpr (minSale_lt_one market hd))).mp (by simpa [minimumFrequency,hC,faceFrequency,q] using ht)
  have hc : mean d ≤ ρ + d 1 := by nlinarith [mul_nonneg ρ.2.1 hq]
  rw [mean_three] at hc
  rw [competitor_surplus] at hC
  rw [profit_three]
  have hx := (hd.1 0).2
  have hy := (hd.1 1).1
  exact le_min (by linarith) (by linarith)

theorem competitiveValue_lt {ρ : ℝ} (hρ : 0 < ρ) : competitiveValue ρ < optimum ρ := by
  by_cases h : ρ ≤ 167/400
  · unfold competitiveValue optimum effectiveCap
    rw [min_eq_left h]
    exact (min_le_left _ _).trans_lt (by linarith)
  · unfold competitiveValue optimum effectiveCap
    rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans_lt (by norm_num)

theorem optimum_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < optimum ρ :=
  mul_pos (by norm_num) (lt_min hρ (by norm_num))

theorem fine_profit (τ : Rule 3) : profit market (fineSales market τ none) = 1/3000 := by
  rw [profit_three]
  norm_num [fineSales,fineRates,fineLimitRate,market,sales]

theorem population_profit (v : BranchFamily 3) (share : ℝ) (τ : Rule 3) :
    populationProfit market v share none τ = share * profit market (limitSales market τ) + (1-share)/3000 := by
  change _ * profit market (limitSales market τ) + _ * profit market (fineSales market τ none) = _
  rw [fine_profit]
  ring

end CQL.Prominence.CapExample
