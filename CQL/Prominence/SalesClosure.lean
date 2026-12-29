module

public import CQL.Prominence.SalesImplementation
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Outside-option boundary recovery and the infimum over all sequences of
fixed-rule limiting sales in Appendix G.14 (G.48)–(G.51), PDF pp. 125–126. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {J : ℕ}

/-- On the nonzero outside-option boundary, approach from policies whose promoted
mean stays strictly between both cutoffs. The policy frequency itself converges. -/
theorem outside_boundary_implementation (M : Market J) (d : Fin J → ℝ)
    (hd : d ∈ feasibleSales M) (hne : d ≠ 0) (hO : surplus M M.outside d = 0) :
    ∃ τ : ℕ → Rule J, (∀ n, 0 < frequency (τ n) ∧ frequency (τ n) < 1 ∧
        promotedMean M (τ n) ∈ Ioo M.outside M.competitor) ∧
      Tendsto (limitSales M ∘ τ) atTop (𝓝 d) ∧
      Tendsto (frequency ∘ τ) atTop (𝓝 (minimumFrequency M d)) := by
  obtain ⟨h,hh⟩ := M.some_above_outside
  let e (i : Fin J) : ℝ := if i = h then 1 else 0
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let a (n : ℕ) (i : Fin J) := (1 - ε n) * d i + ε n * e i
  have he (i : Fin J) : e i ∈ Icc 0 1 := by unfold e; split <;> norm_num
  have heps (n : ℕ) : ε n ∈ Ioc 0 1 := by
    refine ⟨by dsimp [ε]; positivity,(div_le_one (by positivity : 0 < (n : ℝ) + 1)).2 ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have box (n : ℕ) (i : Fin J) : a n i ∈ Icc 0 1 := by
    have hn := sub_nonneg.mpr (heps n).2
    exact ⟨add_nonneg (mul_nonneg hn (hd.1 i).1) (mul_nonneg (heps n).1.le (he i).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hd.1 i).2 hn)
        (mul_le_mul_of_nonneg_left (he i).2 (heps n).1.le)).trans_eq (by ring)⟩
  have sur (c : ℝ) (n : ℕ) :
      surplus M c (a n) = (1-ε n) * surplus M c d + ε n * (M.product h-c) := by
    have unit : surplus M c e = M.product h-c := by simp [surplus,e,mul_ite]
    rw [← unit]
    simp only [surplus,a,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos (n : ℕ) : 0 < surplus M M.outside (a n) := by
    rw [sur,hO,mul_zero,zero_add]
    exact mul_pos (heps n).1 (sub_pos.mpr hh)
  have hc : surplus M M.competitor d < 0 := by
    have hs := mul_pos (sub_pos.mpr M.outside_lt_competitor)
      (sale_sum_pos (fun i => (hd.1 i).1) hne)
    linarith [outside_surplus_eq M d]
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto a atTop (𝓝 d) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [a] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hε).mul_const (d i)).add (hε.mul_const (e i))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((continuous_surplus M M.competitor).tendsto d |>.comp ha).eventually_lt_const hc)
  have each (n : ℕ) := open_sales_implementation M (a (n+N)) (box _) (hpos _) (hN _ (Nat.le_add_left _ _))
  choose τ _hp hlow hhigh hmean hsales hfreq using each
  have hshift := ha.comp (tendsto_add_atTop_nat N)
  refine ⟨τ,fun n => ⟨hlow n,hhigh n,hmean n⟩,hshift.congr fun n => (hsales n).symm,?_⟩
  rw [minimumFrequency,ite_eq_left hc]
  exact ((continuous_stateMean.tendsto d).comp hshift).congr fun n => (hfreq n).symm

/-- Each feasible allocation admits sales and frequency convergence jointly. -/
theorem exists_least_frequency_sequence (M : Market J) (d : Fin J → ℝ) (hd : d ∈ feasibleSales M) :
    ∃ τ : ℕ → Rule J, Tendsto (limitSales M ∘ τ) atTop (𝓝 d) ∧
      Tendsto (frequency ∘ τ) atTop (𝓝 (minimumFrequency M d)) := by
  by_cases hz : d = 0
  · subst d
    obtain ⟨τ,ht,hs,hm⟩ := no_prominence_implementation M
    exact ⟨fun _ => τ,hs ▸ tendsto_const_nhds,(ht.trans hm.symm) ▸ tendsto_const_nhds⟩
  by_cases ho : surplus M M.outside d = 0
  · obtain ⟨τ,_,hs,ht⟩ := outside_boundary_implementation M d hd hz ho
    exact ⟨τ,hs,ht⟩
  · obtain ⟨τ,_,hs,ht⟩ := positive_surplus_implementation M d hd (lt_of_le_of_ne hd.2.1 (Ne.symm ho))
    exact ⟨fun _ => τ,hs ▸ tendsto_const_nhds,ht ▸ tendsto_const_nhds⟩

theorem closure_range_limitSales (M : Market J) : closure (range (limitSales M)) = feasibleSales M := by
  apply Subset.antisymm (closure_minimal (range_subset_iff.mpr fun τ => (limitSales_feasible_and_frequency M τ).1)
    (feasibleSales_closed M))
  intro d hd
  obtain ⟨τ,hs,_⟩ := exists_least_frequency_sequence M d hd
  exact mem_closure_of_tendsto hs (.of_forall fun n => mem_range_self (τ n))

/-- The cheaper formula on the competitive face can only cause a downward jump. -/
theorem lowerSemicontinuousOn_minimumFrequency (M : Market J) :
    LowerSemicontinuousOn (minimumFrequency M) (feasibleSales M) := by
  intro d hd b hb
  by_cases hc : surplus M M.competitor d < 0
  · rw [minimumFrequency,ite_eq_left hc] at hb
    have hmean := continuous_stateMean.continuousWithinAt.tendsto (s := feasibleSales M) (x := d)
    have hsur := (continuous_surplus M M.competitor).continuousWithinAt.tendsto (s := feasibleSales M) (x := d)
    filter_upwards [hmean.eventually_const_lt hb,hsur.eventually_lt_const hc] with x hx hcx
    simpa [minimumFrequency,hcx] using hx
  · rw [minimumFrequency,ite_eq_right hc] at hb
    have hface : ContinuousAt (faceFrequency M) d :=
      (continuous_stateMean.sub (continuous_minSale M)).continuousAt.div
        (continuous_const.sub (continuous_minSale M)).continuousAt (sub_ne_zero.mpr (minSale_lt_one M hd).ne')
    filter_upwards [hface.continuousWithinAt.tendsto.eventually_const_lt hb,self_mem_nhdsWithin] with x hx hD
    unfold minimumFrequency
    split
    · exact hx.trans_le (faceFrequency_le_mean M hD)
    · exact hx

/-- The lower bound holds for every sequence of rules with these limiting sales,
even when the prominence frequencies along the sequence do not converge. -/
theorem minimumFrequency_le_liminf (M : Market J) (d : Fin J → ℝ) (hd : d ∈ feasibleSales M)
    (τ : ℕ → Rule J) (hs : Tendsto (limitSales M ∘ τ) atTop (𝓝 d)) :
    minimumFrequency M d ≤ liminf (frequency ∘ τ) atTop := by
  have hw : Tendsto (limitSales M ∘ τ) atTop (𝓝[feasibleSales M] d) := tendsto_nhdsWithin_iff.mpr
    ⟨hs,.of_forall fun n => (limitSales_feasible_and_frequency M (τ n)).1⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le (x := (1 : ℝ)) atTop (fun n => frequency_le_one M (τ n)))
  filter_upwards [hw.eventually (lowerSemicontinuousOn_minimumFrequency M d hd b hb)] with n hn
  exact hn.le.trans (limitSales_feasible_and_frequency M (τ n)).2

theorem least_frequency_eq_infimum (M : Market J) (d : Fin J → ℝ) (hd : d ∈ feasibleSales M) :
    minimumFrequency M d = sInf (sequenceFrequencyLimits M d) := by
  obtain ⟨τ,hs,ht⟩ := exists_least_frequency_sequence M d hd
  apply Eq.symm
  apply IsLeast.csInf_eq
  exact ⟨⟨τ,hs,ht.liminf_eq.symm⟩,fun _ ⟨z,hz,he⟩ => he ▸ minimumFrequency_le_liminf M d hd z hz⟩

end CQL.Prominence
