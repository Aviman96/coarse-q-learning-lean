module

public import CQL.Prominence.CapExamplePolicies
import Mathlib.Analysis.SpecificLimits.Basic

/-! The explicit policy approaching G.11's supremum and uniqueness of the
policy limit for every approximately optimal sequence, Appendix pp. 119–122. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CapExample

def reducedLowPolicy (ρ ε : ℝ) : Fin 3 → ℝ :=
  ![400 * effectiveCap ρ / 167, 0, (1-ε) * (101 * effectiveCap ρ / 167)]

theorem effectiveCap_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < effectiveCap ρ := lt_min hρ (by norm_num)

theorem reduction_implementation (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) (ε : ℝ)
    (hp : 0 < ε) (hu : ε < 167/303) :
    ∃ τ : Rule 3, ruleVector τ = reducedLowPolicy ρ ε ∧ frequency τ ≤ ρ ∧
      interiorPolicy τ ∧ limitSales market τ = reducedLowPolicy ρ ε := by
  let r := effectiveCap ρ
  have hr : 0 < r := effectiveCap_pos hρ
  have hcap : r ≤ (ρ : ℝ) := min_le_left _ _
  have hx : r ≤ 167/400 := min_le_right _ _
  have he : 0 ≤ 1-ε := by linarith
  have hl : 0 ≤ (1-ε)*(101*r/167) := mul_nonneg he (by positivity)
  have hz : (1-ε)*(101*r/167) ≤ 101*r/167 := by nlinarith [mul_nonneg hp.le hr.le]
  have box (i : Fin 3) : reducedLowPolicy ρ ε i ∈ Icc 0 1 := by
    fin_cases i <;> norm_num [reducedLowPolicy,← show r = effectiveCap ρ from rfl,Set.mem_Icc] <;> constructor <;> linarith
  have hO : 0 < surplus market market.outside (reducedLowPolicy ρ ε) := by
    rw [outside_surplus]
    norm_num [reducedLowPolicy,← show r = effectiveCap ρ from rfl]
    nlinarith [mul_pos hp hr]
  have hC : surplus market market.competitor (reducedLowPolicy ρ ε) < 0 := by
    rw [competitor_surplus]
    norm_num [reducedLowPolicy,← show r = effectiveCap ρ from rfl]
    nlinarith [mul_pos (sub_pos.mpr hu) hr]
  obtain ⟨τ,hvec,hp',hu',ha,hs,ht⟩ := open_sales_implementation market _ box hO hC
  refine ⟨τ,hvec,?_,⟨hp',hu',ha⟩,hs⟩
  rw [ht,mean_three]
  norm_num [reducedLowPolicy,← show r = effectiveCap ρ from rfl]
  linarith

theorem reducedLowPolicy_tendsto (ρ : ℝ) :
    Tendsto (reducedLowPolicy ρ) (𝓝 0) (𝓝 (optimalSales ρ)) := by
  have hc : Continuous (reducedLowPolicy ρ) := by unfold reducedLowPolicy; fun_prop
  simpa [reducedLowPolicy,optimalSales] using hc.tendsto 0

theorem optimal_profit (ρ : ℝ) : profit market (optimalSales ρ) = optimum ρ := by
  rw [profit_three]
  norm_num [optimalSales,optimum]
  ring

theorem implementing_sequence (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) :
    ∃ (ε : ℕ → ℝ) (τ : ℕ → Rule 3), Tendsto ε atTop (𝓝 0) ∧ StrictAnti ε ∧
      (∀ n, 0 < ε n ∧ ε n < 167/303 ∧ ruleVector (τ n) = reducedLowPolicy ρ (ε n) ∧
        frequency (τ n) ≤ ρ ∧ interiorPolicy (τ n) ∧ limitSales market (τ n) = reducedLowPolicy ρ (ε n)) ∧
      Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ)) := by
  let ε (n : ℕ) : ℝ := (1/2) * (1/((n:ℝ)+1))
  have he : Tendsto ε atTop (𝓝 0) := by simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2 : ℝ)
  have hε (n : ℕ) : 0 < ε n ∧ ε n < 167/303 := by
    have hu : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [ε]; positivity,by dsimp [ε]; linarith⟩
  have anti : StrictAnti ε := by
    intro m n h
    apply mul_lt_mul_of_pos_left _ (by norm_num : (0:ℝ)<1/2)
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (Nat.add_lt_add_right h 1)
  choose τ hv hc hi hs using fun n => reduction_implementation ρ hρ (ε n) (hε n).1 (hε n).2
  have hcProfit : Continuous (profit market) := by unfold profit mean; fun_prop
  refine ⟨ε,τ,he,anti,fun n => ⟨(hε n).1,(hε n).2,hv n,hc n,hi n,hs n⟩,?_⟩
  rw [← optimal_profit]
  exact ((hcProfit.tendsto _).comp ((reducedLowPolicy_tendsto ρ).comp he)).congr fun n => congrArg (profit market) (hs n).symm

def noProminence : Rule 3 := fun _ => ⟨0,by norm_num,by norm_num⟩

@[simp] theorem frequency_noProminence : frequency noProminence = 0 := by simp [noProminence,frequency,mean]

theorem zero_cap_policy (τ : Rule 3) (h : frequency τ ≤ 0) :
    τ = noProminence ∧ coarseProfit τ = 0 ∧
      welfare market (limitSales market τ) (limitCompetitor market τ) (limitOutside market τ) = 11/10 := by
  have ht := le_antisymm h (frequency_nonneg τ)
  have hs : limitSales market τ = 0 := by funext i; simp [limitSales,limitRates,ht,sales]
  refine ⟨funext (fun i => Subtype.ext ((frequency_eq_zero_iff market τ).mp ht i)),?_,?_⟩
  · simp [coarseProfit,hs,profit,mean]
  · rw [hs]
    simp [limitCompetitor,limitOutside,limitRates,ht,welfare,mean,market]

theorem profit_supremum (ρ : Fraction) : policyValue coarseProfit (some ρ) = optimum ρ := by
  let S := coarseProfit '' {τ : Rule 3 | permitted (some ρ) τ}
  have hne : S.Nonempty := ⟨_,noProminence,frequency_noProminence.le.trans ρ.2.1,rfl⟩
  have upper : ∀ s ∈ S, s ≤ optimum ρ := by
    rintro _ ⟨τ,hcap,rfl⟩
    rcases eq_or_lt_of_le ρ.2.1 with h | h
    · have hτ : frequency τ ≤ 0 := by simpa only [←h] using (show frequency τ ≤ ρ from hcap)
      rw [(zero_cap_policy _ hτ).2.1,← h]; norm_num [optimum,effectiveCap]
    · exact coarseProfit_le ρ h τ hcap
  have bound : BddAbove S := ⟨_,upper⟩
  change sSup S = _
  apply le_antisymm (csSup_le hne upper)
  rcases eq_or_lt_of_le ρ.2.1 with h | h
  · have hzero := le_csSup bound (show coarseProfit noProminence ∈ S from
        ⟨noProminence,frequency_noProminence.le.trans ρ.2.1,rfl⟩)
    rw [(zero_cap_policy _ frequency_noProminence.le).2.1] at hzero
    rw [← h]
    norm_num [optimum,effectiveCap]
    exact hzero
  · obtain ⟨ε,τ,_,_,hp,ht⟩ := implementing_sequence ρ h
    exact le_of_tendsto ht (.of_forall fun n => le_csSup bound ⟨τ n,(hp n).2.2.2.1,rfl⟩)

theorem eventually_interior {ρ : Fraction} (hρ : 0 < (ρ : ℝ)) (τ : ℕ → Rule 3)
    (hcap : ∀ n, frequency (τ n) ≤ ρ) (hprofit : Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ))) :
    ∀ᶠ n in atTop, interiorPolicy (τ n) := by
  filter_upwards [hprofit.eventually_const_lt (secondaryBound_lt hρ)] with n hn
  exact (policy_cases ρ hρ (τ n) (hcap n)).resolve_right hn.not_ge

/-- All feasible profit-approaching sequences have the same policy limit,
including at the saturation threshold and for larger caps. -/
theorem policy_limit {ρ : Fraction} (hρ : 0 < (ρ : ℝ)) (τ : ℕ → Rule 3)
    (hcap : ∀ n, frequency (τ n) ≤ ρ) (hprofit : Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ))) :
    Tendsto (ruleVector ∘ τ) atTop (𝓝 (optimalSales ρ)) := by
  let A := {d : Fin 3 → ℝ | d ∈ Icc 0 1 ∧ mean d ≤ ρ ∧ 0 ≤ surplus market market.outside d}
  have hA : IsCompact A := isCompact_Icc.inter_right
    ((isClosed_le continuous_stateMean continuous_const).inter (isClosed_le continuous_const (continuous_surplus _ _)))
  have hi := eventually_interior hρ τ hcap hprofit
  have ha : ∀ᶠ n in atTop, (ruleVector ∘ τ) n ∈ A :=
    hi.mono fun n hn => ⟨⟨fun i => (τ n i).2.1,fun i => (τ n i).2.2⟩,hcap n,(interior_outside_surplus hn).le⟩
  have hl : Tendsto (profit market ∘ (ruleVector ∘ τ)) atTop (𝓝 (optimum ρ)) := by
    apply hprofit.congr'
    exact hi.mono fun _ hn => congrArg (profit market) (interior_sales hn)
  have hc : Continuous (profit market) := by unfold profit mean; fun_prop
  apply hA.tendsto_nhds_of_unique_mapClusterPt ha
  intro d hd hcl
  obtain ⟨σ,hσ,hlim⟩ := hcl.tendsto_subseq
  exact (first_program ρ d (hd.1.2 0) (hd.1.1 1) hd.2.1 hd.2.2).2
    (tendsto_nhds_unique ((hc.tendsto d).comp hlim) (hl.comp hσ.tendsto_atTop))

end CQL.Prominence.CapExample
