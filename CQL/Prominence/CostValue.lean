module

public import CQL.Prominence.SalesClosure
public import CQL.Prominence.SparseOptima

/-! Proposition G.15, equation (G.52), Appendix pp. 126–127. The value is
the supremum of actual fixed-rule net profits. The closed allocation problem
uses the least exact or limiting frequency proved in G.14. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def netProfit (M : Market J) (c : ℝ) (τ : Rule J) : ℝ :=
  profit M (limitSales M τ) - c * frequency τ

def allocationNet (M : Market J) (c : ℝ) (d : Fin J → ℝ) : ℝ :=
  profit M d - c * minimumFrequency M d

def costValue (M : Market J) (c : ℝ) : ℝ := sSup (range (netProfit M c))

theorem feasibleSales_compact (M : Market J) : IsCompact (feasibleSales M) :=
  isCompact_Icc.of_isClosed_subset (feasibleSales_closed M)
    (fun _ hd => ⟨fun i => (hd.1 i).1,fun i => (hd.1 i).2⟩ :
      feasibleSales M ⊆ Icc (0 : Fin J → ℝ) 1)

@[fun_prop] theorem continuous_profit (M : Market J) : Continuous (profit M) := by
  unfold profit mean
  fun_prop

theorem upperSemicontinuousOn_allocationNet (M : Market J) {c : ℝ} (hc : 0 ≤ c) :
    UpperSemicontinuousOn (allocationNet M c) (feasibleSales M) := by
  have hn : Continuous (fun t : ℝ => -(c * t)) := by fun_prop
  have ha : Antitone (fun t : ℝ => -(c * t)) := fun _ _ h => neg_le_neg (mul_le_mul_of_nonneg_left h hc)
  change UpperSemicontinuousOn (fun d => profit M d - c * minimumFrequency M d) (feasibleSales M)
  simpa only [sub_eq_add_neg,Function.comp_apply] using
    (continuous_profit M).continuousOn.upperSemicontinuousOn.add
      (hn.comp_lowerSemicontinuousOn_antitone (lowerSemicontinuousOn_minimumFrequency M) ha)

theorem netProfit_le_allocationNet (M : Market J) {c : ℝ} (hc : 0 ≤ c) (τ : Rule J) :
    netProfit M c τ ≤ allocationNet M c (limitSales M τ) :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (limitSales_feasible_and_frequency M τ).2 hc) _

/-- The G.14 sequence approaches all three quantities jointly, even at the
outside boundary where the least-frequency value can be unattained. -/
theorem exists_allocationNet_sequence (M : Market J) (c : ℝ) {d : Fin J → ℝ} (hd : d ∈ feasibleSales M) :
    ∃ τ : ℕ → Rule J, Tendsto (limitSales M ∘ τ) atTop (𝓝 d) ∧
      Tendsto (frequency ∘ τ) atTop (𝓝 (minimumFrequency M d)) ∧
      Tendsto (netProfit M c ∘ τ) atTop (𝓝 (allocationNet M c d)) := by
  obtain ⟨τ,hs,ht⟩ := exists_least_frequency_sequence M d hd
  exact ⟨τ,hs,ht,((continuous_profit M).continuousAt.tendsto.comp hs).sub (ht.const_mul c)⟩

private theorem actual_bounded (M : Market J) {c : ℝ} (hc : 0 ≤ c) : BddAbove (range (netProfit M c)) := by
  obtain ⟨d,hd,hm⟩ := (upperSemicontinuousOn_allocationNet M hc).exists_isMaxOn
    ⟨0,zero_mem_feasibleSales M⟩ (feasibleSales_compact M)
  exact ⟨allocationNet M c d,fun _ ⟨τ,he⟩ => he ▸
    (netProfit_le_allocationNet M hc τ).trans ((isMaxOn_iff.mp hm) _ (limitSales_feasible_and_frequency M τ).1)⟩

theorem netProfit_le_costValue (M : Market J) {c : ℝ} (hc : 0 ≤ c) (τ : Rule J) :
    netProfit M c τ ≤ costValue M c := le_csSup (actual_bounded M hc) (mem_range_self τ)

theorem allocationNet_le_costValue (M : Market J) {c : ℝ} (hc : 0 ≤ c) {d : Fin J → ℝ} (hd : d ∈ feasibleSales M) :
    allocationNet M c d ≤ costValue M c := by
  obtain ⟨τ,_,_,ht⟩ := exists_allocationNet_sequence M c hd
  exact le_of_tendsto ht (.of_forall fun n => netProfit_le_costValue M hc (τ n))

/-- The policy supremum equals the attained maximum on the allocation domain. -/
theorem costValue_isGreatest (M : Market J) {c : ℝ} (hc : 0 ≤ c) :
    IsGreatest (allocationNet M c '' feasibleSales M) (costValue M c) := by
  obtain ⟨d,hd,hm⟩ := (upperSemicontinuousOn_allocationNet M hc).exists_isMaxOn
    ⟨0,zero_mem_feasibleSales M⟩ (feasibleSales_compact M)
  have he : costValue M c = allocationNet M c d := by
    refine le_antisymm (csSup_le (range_nonempty _) ?_) (allocationNet_le_costValue M hc hd)
    rintro _ ⟨τ,rfl⟩
    exact (netProfit_le_allocationNet M hc τ).trans ((isMaxOn_iff.mp hm) _ (limitSales_feasible_and_frequency M τ).1)
  exact ⟨⟨d,hd,he.symm⟩,fun _ ⟨_,hz,eqn⟩ => eqn ▸ allocationNet_le_costValue M hc hz⟩

theorem netProfit_zero_rule (M : Market J) (c : ℝ) : netProfit M c 0 = 0 := by
  have ht : frequency (0 : Rule J) = 0 := by simp [frequency,mean]
  simp [netProfit,limitSales,limitRates,ht,profit,mean,sales]

theorem costValue_nonneg (M : Market J) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ costValue M c :=
  (netProfit_zero_rule M c).symm.le.trans (netProfit_le_costValue M hc 0)

theorem zero_rule_optimal_at_zero_value (M : Market J) {c : ℝ} (hc : 0 ≤ c) (hv : costValue M c = 0) :
    selectedMax (netProfit M c) none 0 := by
  refine ⟨⟨trivial,fun τ _ => (netProfit_le_costValue M hc τ).trans_eq (hv.trans (netProfit_zero_rule M c).symm)⟩,?_⟩
  intro τ _
  simpa [frequency,mean] using frequency_nonneg τ

theorem optimal_allocation_implementation (M : Market J) (c : ℝ) {d : Fin J → ℝ} (hd : d ∈ feasibleSales M)
    (hO : 0 < surplus M M.outside d) (hv : allocationNet M c d = costValue M c) :
    let q := if surplus M M.competitor d < 0 then 0 else minSale M d
    ∃ τ : Rule J, (∀ i, (τ i : ℝ) = (d i-q)/(1-q)) ∧ limitSales M τ = d ∧
      frequency τ = minimumFrequency M d ∧ netProfit M c τ = costValue M c := by
  obtain ⟨τ,hp,hs,ht⟩ := positive_surplus_implementation M d hd hO
  exact ⟨τ,hp,hs,ht,by rwa [netProfit,hs,ht]⟩

end CQL.Prominence
