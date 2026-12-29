module

public import CQL.Prominence.CapExample
import CQL.Prominence.DeterministicRules

/-! The fixed-rule cases in the proof of G.11. The outside tie produces
half-sales, and the competitor tie has the second program's uniform upper bound. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CapExample

def coarseProfit (τ : Rule 3) : ℝ := profit market (limitSales market τ)

def interiorPolicy (τ : Rule 3) : Prop :=
  0 < frequency τ ∧ frequency τ < 1 ∧ promotedMean market τ ∈ Ioo market.outside market.competitor

theorem interior_sales {τ : Rule 3} (h : interiorPolicy τ) : limitSales market τ = ruleVector τ := by
  funext i
  simp [limitSales,limitRates_of_promotedMean_le h.1 h.2.1 h.2.2.1 h.2.2.2.le,sales,ruleVector]

theorem interior_outside_surplus {τ : Rule 3} (h : interiorPolicy τ) :
    0 < surplus market market.outside (ruleVector τ) := by
  rw [surplus_rule,surplusMoment_eq_frequency _ _ _ h.1]
  exact mul_pos market.card_pos (mul_pos h.1 (sub_pos.mpr h.2.2.1))

private theorem mixed_face {J : ℕ} (M : Market J) (τ : Rule J) (hp : 0 < frequency τ)
    (hu : frequency τ < 1) (ha : M.competitor < promotedMean M τ) :
    surplus M M.competitor (limitSales M τ) = 0 := by
  let H := surplusMoment M M.competitor (ruleVector τ)
  let q := mixingRate M τ
  have hH : 0 < H := by rw [show H = _ from surplusMoment_eq_frequency M _ τ hp]; exact mul_pos hp (sub_pos.mpr ha)
  have he := (eq_div_iff (add_pos (sub_pos.mpr (M.mean_lt_outside.trans M.outside_lt_competitor)) hH).ne').mp
    (mixingRate_eq_surplus M τ hp hu)
  have hs : limitSales M τ = fun i => q+(1-q)*(ruleVector τ i) := by
    funext i
    simp only [limitSales,limitRates_of_promotedMean_gt hp hu ha,sales,ruleVector,q]
    ring
  rw [hs,surplus_add_const,surplus_one,surplus_rule]
  change q * (J * (mean M.product - M.competitor)) + (1-q) * (J*H) = 0
  change q*(M.competitor-mean M.product+H)=H at he
  linear_combination -(J:ℝ)*he

def secondaryBound (ρ : ℝ) : ℝ := max (optimum ρ / 2) (competitiveValue ρ)

theorem secondaryBound_lt {ρ : ℝ} (hρ : 0 < ρ) : secondaryBound ρ < optimum ρ :=
  max_lt (by linarith [optimum_pos hρ]) (competitiveValue_lt hρ)

/-- Every feasible policy outside the strictly intermediate promoted-mean regime
has a profit uniformly separated from the first program's positive value. -/
theorem policy_cases (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) (τ : Rule 3) (hcap : frequency τ ≤ ρ) :
    interiorPolicy τ ∨ coarseProfit τ ≤ secondaryBound ρ := by
  have hz (he : limitSales market τ = 0) : coarseProfit τ ≤ secondaryBound ρ := by
    rw [coarseProfit,he,profit_three]
    simp only [Pi.zero_apply,zero_add,zero_div]
    exact (by linarith [optimum_pos hρ] : 0 ≤ optimum ρ/2).trans (le_max_left _ _)
  have hf (he : surplus market market.competitor (limitSales market τ) = 0) :
      coarseProfit τ ≤ secondaryBound ρ := by
    obtain ⟨hd,ht⟩ := limitSales_feasible_and_frequency market τ
    exact (competitive_bound ρ _ hd he (ht.trans hcap)).trans (le_max_right _ _)
  by_cases hend : frequency τ = 0 ∨ frequency τ = 1
  · exact Or.inr (hz (limitSales_endpoint hend))
  have hp := lt_of_le_of_ne (frequency_nonneg τ) (fun he => hend (.inl he.symm))
  have hu := lt_of_le_of_ne (frequency_le_one market τ) (fun he => hend (.inr he))
  rcases lt_trichotomy (promotedMean market τ) market.outside with ha | ha | ha
  · exact Or.inr (hz (limitSales_of_promotedMean_lt ha))
  · have hs : limitSales market τ = fun i => (τ i : ℝ)/2 := by
      funext i
      simp [limitSales,limitRates,hend,ha,sales,div_eq_mul_inv]
    have hD : surplus market market.outside (ruleVector τ) = 0 := by
      rw [surplus_rule,surplusMoment_eq_frequency _ _ _ hp,ha]; ring
    have hupp := (first_program ρ (ruleVector τ) (τ 0).2.2 (τ 1).2.1 hcap hD.ge).1
    have he : coarseProfit τ = profit market (ruleVector τ)/2 := by
      simp only [coarseProfit,hs,profit_three,ruleVector]; ring
    exact Or.inr (he.le.trans ((div_le_div_of_nonneg_right hupp (by norm_num)).trans (le_max_left _ _)))
  · rcases lt_trichotomy (promotedMean market τ) market.competitor with hc | hc | hc
    · exact Or.inl ⟨hp,hu,ha,hc⟩
    · apply Or.inr (hf ?_)
      have hs : limitSales market τ = ruleVector τ := by
        funext i
        simp [limitSales,limitRates_of_promotedMean_le hp hu ha hc.le,sales,ruleVector]
      rw [hs,surplus_rule,surplusMoment_eq_frequency _ _ _ hp,hc]; ring
    · exact Or.inr (hf (mixed_face market τ hp hu hc))

theorem coarseProfit_le (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) (τ : Rule 3) (hcap : frequency τ ≤ ρ) :
    coarseProfit τ ≤ optimum ρ := by
  rcases policy_cases ρ hρ τ hcap with h | h
  · rw [coarseProfit,interior_sales h]
    exact (first_program ρ _ (τ 0).2.2 (τ 1).2.1 hcap (interior_outside_surplus h).le).1
  · exact h.trans (secondaryBound_lt hρ).le

theorem nonattainment (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) (τ : Rule 3) (hcap : frequency τ ≤ ρ) :
    coarseProfit τ < optimum ρ := by
  rcases policy_cases ρ hρ τ hcap with h | h
  · apply lt_of_le_of_ne (coarseProfit_le ρ hρ τ hcap)
    intro he
    rw [coarseProfit,interior_sales h] at he
    have hD := interior_outside_surplus h
    have hu := (first_program ρ _ (τ 0).2.2 (τ 1).2.1 hcap hD.le).2 he
    change ruleVector τ = optimalSales ρ at hu
    rw [hu,outside_surplus] at hD
    norm_num [optimalSales] at hD
    linarith
  · exact h.trans_lt (secondaryBound_lt hρ)

end CQL.Prominence.CapExample
