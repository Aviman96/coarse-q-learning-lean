module

public import CQL.Prominence.CostAttainment

/-! G.15 one-state sufficiency, Appendix pp. 126–127. On the true one-moment
sales fiber the cost is linear in policy coordinates. Net profit and then
negative frequency can therefore be optimized at a sparse point. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem sparse_netProfit_improvement (M : Market J) (c : ℝ) (τ : Rule J) :
    ∃ z : Rule J, fractionalCount z ≤ 1 ∧ netProfit M c τ ≤ netProfit M c z ∧
      (netProfit M c τ = netProfit M c z → frequency z ≤ frequency τ) := by
  by_cases hz : frequency τ = 0
  · exact ⟨τ,by simp [fractionalCount,fractionalCoordinates,ruleVector,(frequency_eq_zero_iff M τ).mp hz],le_rfl,fun _ => le_rfl⟩
  obtain ⟨row,A,B,hs⟩ := sales_single_fiber M τ (lt_of_le_of_ne (frequency_nonneg τ) (Ne.symm hz))
  let score := profitSlope M 1 none A B - c • weightedPolicy 1
  let b := profitIntercept M 1 none B
  have ha (p : Rule J) (hp : row (ruleVector p) = row (ruleVector τ)) :
      netProfit M c p = score (ruleVector p) + b := by
    have hg : profit M (sales p A B) = profitSlope M 1 none A B (ruleVector p) + b := by
      simpa only [one_mul,sub_self,zero_mul,add_zero] using profit_fixed_rates M p 1 none A B
    rw [netProfit,hs p hp,hg]
    simp only [score,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,weightedPolicy_one]
    ring
  obtain ⟨z,he,hcount,hm,ht⟩ := sparse_moment_rule (k := 1) (fun _ => row) score (-weightedPolicy 1) τ
  have hτ := ha τ rfl
  have hzr := ha z (he 0)
  refine ⟨z,hcount,by rw [hτ,hzr]; exact add_le_add (hm τ (fun _ => rfl)) le_rfl,?_⟩
  intro eqn
  rw [hτ,hzr] at eqn
  simpa only [LinearMap.neg_apply,weightedPolicy_one,neg_le_neg_iff] using ht τ (fun _ => rfl) (add_right_cancel eqn)

theorem sparse_cost_optimum (M : Market J) {c : ℝ} (hc : 0 ≤ c) {τ : Rule J}
    (hτ : netProfit M c τ = costValue M c) :
    ∃ z, fractionalCount z ≤ 1 ∧ netProfit M c z = costValue M c ∧ frequency z ≤ frequency τ := by
  obtain ⟨z,hn,hm,ht⟩ := sparse_netProfit_improvement M c τ
  have he := le_antisymm hm ((netProfit_le_costValue M hc z).trans_eq hτ.symm)
  exact ⟨z,hn,he.symm.trans hτ,ht he⟩

theorem sparse_selected_cost_optimum (M : Market J) (c : ℝ) {τ : Rule J}
    (hτ : selectedMax (netProfit M c) none τ) :
    ∃ z, selectedMax (netProfit M c) none z ∧ fractionalCount z ≤ 1 ∧ frequency z = frequency τ := by
  obtain ⟨z,hn,hm,ht⟩ := sparse_netProfit_improvement M c τ
  have he := le_antisymm hm (hτ.1.2 z trivial)
  have hz : policyMax (netProfit M c) none z := ⟨trivial,fun y h => (hτ.1.2 y h).trans_eq he⟩
  exact ⟨z,⟨hz,fun y hy => (ht he).trans (hτ.2 y hy)⟩,hn,le_antisymm (ht he) (hτ.2 z hz)⟩

theorem replace_cost_supremizing_sequence (M : Market J) {c : ℝ} (hc : 0 ≤ c) (τ : ℕ → Rule J)
    (ht : Tendsto (netProfit M c ∘ τ) atTop (𝓝 (costValue M c))) :
    ∃ z : ℕ → Rule J, (∀ n, fractionalCount (z n) ≤ 1 ∧ netProfit M c (τ n) ≤ netProfit M c (z n)) ∧
      Tendsto (netProfit M c ∘ z) atTop (𝓝 (costValue M c)) := by
  choose z hn hm _ using fun n => sparse_netProfit_improvement M c (τ n)
  exact ⟨z,fun n => ⟨hn n,hm n⟩,tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds hm
    (fun n => netProfit_le_costValue M hc (z n))⟩

theorem exists_sparse_cost_sequence (M : Market J) {c : ℝ} (hc : 0 ≤ c) :
    ∃ z : ℕ → Rule J, (∀ n, fractionalCount (z n) ≤ 1) ∧ Tendsto (netProfit M c ∘ z) atTop (𝓝 (costValue M c)) := by
  obtain ⟨d,hd,he⟩ := (costValue_isGreatest M hc).1
  obtain ⟨τ,_,_,ht⟩ := exists_allocationNet_sequence M c hd
  rw [he] at ht
  obtain ⟨z,hz,hl⟩ := replace_cost_supremizing_sequence M hc τ ht
  exact ⟨z,fun n => (hz n).1,hl⟩

end CQL.Prominence
