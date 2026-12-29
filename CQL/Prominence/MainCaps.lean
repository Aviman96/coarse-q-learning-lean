module

public import CQL.Prominence.NeutralCapExample
public import CQL.Prominence.CapExampleWelfare
public import CQL.Prominence.DeterministicRules

/-! Regulation with prominence caps, main article, November p. 35, line 1357. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem main_caps_general (M : Market J) (ρ : Fraction) :
    capValue M ρ = max (directValue M ρ) (competitorValue M ρ) ∧
    (∃ p : ℕ → Rule J, capApproaching M ρ p ∧ ∀ n, fractionalCount (p n) ≤ 2) ∧
    ((∃ p ∈ cappedRules ρ, capProfit M p = capValue M ρ ∧ capWelfare M p = M.competitor) ↔ directValue M ρ ≤ competitorValue M ρ) ∧
    (0 < (ρ:ℝ) → 0 < capValue M ρ →
      ((∀ p : ℕ → Rule J, capApproaching M ρ p → Tendsto (capWelfare M ∘ p) atTop (𝓝 M.competitor)) ↔ optimalSalesGap M ρ = 0)) ∧
    ∀ (share : Fraction) (p : Rule J), ∃ r : Rule J, frequency r = frequency p ∧ fractionalCount r ≤ 2 ∧
      capMixedProfit M share p ≤ capMixedProfit M share r :=
  ⟨cap_value_eq_max M ρ,exists_capped_sparse_sequence M ρ,neutral_attainment_iff M ρ,cap_all_neutral_iff M ρ,
    fun share p => by obtain ⟨r,hf,hs,profit,_⟩ := capped_fixed_mix_replacement M share p; exact ⟨r,hf,hs,profit⟩⟩

namespace CapExample

theorem main_caps_every_positive (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) :
    capValue market ρ = optimum ρ ∧ 11/10-effectiveCap ρ/10 < market.competitor ∧
    ∀ p : ℕ → Rule 3, capApproaching market ρ p →
      Tendsto (capWelfare market ∘ p) atTop (𝓝 (11/10-effectiveCap ρ/10)) := by
  have value : capValue market ρ = optimum ρ := profit_supremum ρ
  refine ⟨value,coarse_welfare_lt_baseline hρ,fun p hp => ?_⟩
  exact coarse_welfare_limit hρ p hp.1 (value ▸ hp.2)

/-- Along positive caps tending down to zero, the limiting welfare loss vanishes. -/
theorem main_caps_vanishing_loss : Tendsto (fun ρ : ℝ => effectiveCap ρ/10) (𝓝[>] 0) (𝓝 0) := by
  have continuousLoss : Continuous (fun ρ : ℝ => effectiveCap ρ/10) := by unfold effectiveCap; fun_prop
  simpa only [effectiveCap,show min (0:ℝ) (167/400) = 0 by norm_num,zero_div] using
    ((continuousLoss.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))

/-- In the three-state example, set the cap to the frequency of the unique deterministic optimum. -/
theorem main_caps_deterministic_frequency :
    StrictOptimum (deterministicProfit market) {0} ∧ frequency (deterministicRule ({0} : Finset (Fin 3))) = 1/3 ∧
    ∀ p : ℕ → Rule 3, capApproaching market ⟨1/3,by norm_num,by norm_num⟩ p →
      Tendsto (capWelfare market ∘ p) atTop (𝓝 (16/15)) := by
  refine ⟨?_,by norm_num,?_⟩
  · intro P hn
    have enumeration : ∀ s : Finset (Fin 3), s ≠ {0} → s = ∅ ∨ s = {1} ∨ s = {2} ∨ s = {0,1} ∨ s = {0,2} ∨ s = {1,2} ∨ s = Finset.univ := by decide
    rcases enumeration P hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [deterministicProfit,limitSales,limitRates,mixingRate,competitiveMean,market,profit,frequency,promotedMean,promotedMass,mean,sales,Fin.sum_univ_three,coe_deterministicRule] <;> norm_num
  · intro p hp
    have result := (main_caps_every_positive ⟨1/3,by norm_num,by norm_num⟩ (by norm_num)).2.2 p hp
    norm_num [effectiveCap] at result
    exact result

/-- The printed (4/5,0,1/5) reallocation pays more at exactly the winning deterministic frequency and lowers consumer welfare. -/
theorem main_caps_reallocation :
    ∃ r : Rule 3, frequency r = frequency (deterministicRule ({0} : Finset (Fin 3))) ∧
      (r 0 : ℝ) < 1 ∧ 0 < (r 2 : ℝ) ∧ market.product 2 < market.product 0 ∧ market.margin 0 < market.margin 2 ∧
      deterministicProfit market {0} < capProfit market r ∧ capWelfare market r < capWelfare market (deterministicRule {0}) := by
  let r : Rule 3 := ![⟨4/5,by norm_num,by norm_num⟩,0,⟨1/5,by norm_num,by norm_num⟩]
  refine ⟨r,?_,by norm_num [r],by norm_num [r],by norm_num [market],by norm_num [market],?_,?_⟩
  · norm_num [r,frequency,mean,Fin.sum_univ_three]
  all_goals
    simp only [deterministicProfit,capProfit,capWelfare,limitSales,limitCompetitor,limitOutside,welfare,limitRates,mixingRate,competitiveMean,
      r,market,profit,frequency,promotedMean,promotedMass,mean,sales,Fin.sum_univ_three,coe_deterministicRule]
    norm_num

end CapExample
end CQL.Prominence
