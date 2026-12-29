module

public import CQL.Prominence.CostExampleOptimum

/-! G.16.p4. The full left-hand approach to 3/5 in low-state promotion
is asymptotically globally optimal at zero cost. Appendix pp. 128–129. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CostExample

def threeFifths : Fraction := ⟨3/5,by norm_num,by norm_num⟩

theorem costless_value : costValue market 0 = 4/5 := by
  obtain ⟨d,hd,he⟩ := (costValue_isGreatest market (by norm_num : (0:ℝ) ≤ 0)).1
  obtain ⟨hb,_,hu⟩ := (feasible_iff _).1 hd
  have hl := allocationNet_le_costValue market (by norm_num : (0:ℝ) ≤ 0) full_costless_boundary
  rw [boundary_net] at hl
  change profit market d - 0 * minimumFrequency market d = costValue market 0 at he
  rw [profit_eq] at he
  linarith [(hb 0).2]

theorem left_profit_welfare (c : ℝ) :
    Tendsto (fun t => netProfit market c (lowRule t)) (𝓝[<] threeFifths) (𝓝 ((1-c)*(4/5))) ∧
    Tendsto (fun t => realizedWelfare (lowRule t)) (𝓝[<] threeFifths) (𝓝 (13/5)) := by
  have hlim : Tendsto (fun t : Fraction => (t:ℝ)) (𝓝[<] threeFifths) (𝓝 (3/5)) :=
    continuous_subtype_val.continuousWithinAt.tendsto
  have eventual : ∀ᶠ t : Fraction in 𝓝[<] threeFifths, (1/3:ℝ) < t ∧ (t:ℝ) < 3/5 := by
    filter_upwards [hlim.eventually_const_lt (by norm_num : (1/3:ℝ) < 3/5),self_mem_nhdsWithin] with t hl hu
    exact ⟨hl,hu⟩
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add hlim).div_const 2
  have hw := (tendsto_const_nhds (x := (2:ℝ))).add (((tendsto_const_nhds (x := (1:ℝ))).sub hlim).const_mul (3/2))
  constructor
  · have hnet := ht.const_mul (1-c)
    norm_num at hnet
    exact hnet.congr' (eventual.mono fun t h => ((direct_accounting t h.1 h.2).2.2.1 c).symm)
  · norm_num at hw
    exact hw.congr' (eventual.mono fun t h => (direct_accounting t h.1 h.2).2.2.2.symm)

theorem costless_approach :
    Tendsto (fun t => netProfit market 0 (lowRule t)) (𝓝[<] threeFifths) (𝓝 (costValue market 0)) ∧
    Tendsto (fun t => netProfit market (2/3) (lowRule t)) (𝓝[<] threeFifths) (𝓝 (4/15)) ∧
    Tendsto (fun t => realizedWelfare (lowRule t)) (𝓝[<] threeFifths) (𝓝 (13/5)) := by
  refine ⟨?_,?_,(left_profit_welfare 0).2⟩
  · rw [costless_value]
    simpa only [sub_zero,one_mul] using (left_profit_welfare 0).1
  · convert (left_profit_welfare (2/3)).1 using 1; norm_num

end CQL.Prominence.CostExample
