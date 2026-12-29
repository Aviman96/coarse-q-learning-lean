module

public import CQL.Prominence.RandomPopulation
public import CQL.Prominence.RandomLimits

/-! December G.5–G.7. Calibration, exact perturbation accounting
and the welfare limits for each binding implementation. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem finite_purchase_calibration (M : Market J) (p : Rule J) (β : Sensitivity) :
    let v := equilibriumBranch M p β
    v * ∑ i, finiteSales M p β v i = ∑ i, M.product i * finiteSales M p β v i := by
  have bal := (fixed_iff_calibration M p β _).mp (equilibriumBranch_isBranch M p β)
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at bal
  exact (sub_eq_zero.mp bal).symm

theorem limit_purchase_calibration (M : Market J) (p : Rule J) :
    (limitRates M p).valuation * ∑ i, limitSales M p i = ∑ i, M.product i * limitSales M p i := by
  have bal := limit_surplus_value M p (limitRates M p).valuation
  rw [sub_self,zero_mul,mul_zero,surplus] at bal
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at bal
  exact (sub_eq_zero.mp bal).symm

theorem positive_purchase_valuation (M : Market J) (p : Rule J) (pos : 0 < ∑ i, limitSales M p i) :
    M.outside ≤ (limitRates M p).valuation ∧
    (limitRates M p).valuation = (∑ i, M.product i * limitSales M p i) / ∑ i, limitSales M p i := by
  have ho := (random_sales_feasible M p).2
  rw [limit_surplus_value] at ho
  have mass : 0 < mean (limitSales M p) := div_pos pos M.card_pos
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right ho M.card_pos) mass),
    (eq_div_iff pos.ne').2 (limit_purchase_calibration M p)⟩

theorem random_supremum (M : Market J) :
    sSup (range (randomProfit M)) = sSup (profit M '' randomSales M) ∧
    IsGreatest (profit M '' randomSales M) (sSup (range (randomProfit M))) := by
  have g := random_program_maximum M
  exact ⟨g.csSup_eq.symm,g⟩

namespace RecoveryIndex
variable {M : Market J} {d : Rule J} {j : Fin J}

theorem promoted_mean (h : RecoveryIndex M d j) {ε : ℝ} (he : ε ∈ Ioo 0 (d j : ℝ)) :
    promotedMean M (lowerAt d j ε) =
      M.outside + ε * shortfall M j / ∑ i, ruleVector (lowerAt d j ε) i := by
  let p := lowerAt d j ε
  have s : surplus M M.outside (ruleVector p) = ε * shortfall M j := (h.adjust he).2.2.2.2.1
  have pos : 0 < frequency p := by
    refine lt_of_le_of_ne (frequency_nonneg p) fun hz => ?_
    have eq : ruleVector p = 0 := funext ((frequency_eq_zero_iff M p).mp hz.symm)
    rw [eq,surplus_zero] at s
    exact (mul_pos he.1 (sub_pos.mpr h.deficit)).ne s
  rw [surplus_rule,surplusMoment_eq_frequency M _ p pos,← mul_assoc] at s
  have total : ∑ i, ruleVector p i = J * frequency p :=
    (mul_div_cancel₀ _ M.card_pos.ne').symm
  change promotedMean M p = M.outside + _ / ∑ i, ruleVector p i
  rw [total,← s,mul_div_cancel_left₀ _ (mul_pos M.card_pos pos).ne']
  ring

theorem fine_exact (h : RecoveryIndex M d j) {ε : ℝ} (he : ε ∈ Ioo 0 (d j : ℝ)) :
    fineProfit M (lowerAt d j ε) = fineValue M :=
  fineProfit_of_full M _ (h.adjust he).2.2.2.1

theorem coarse_outcomes (h : RecoveryIndex M d j) :
    CoarseConvergence M (lowerAt d j) (𝓝[>] (0:ℝ)) (ruleVector d) := by
  obtain ⟨i,hi⟩ := M.some_above_outside
  apply binding_outcomes M (fun k => (d k).2) h.binding i (h.full i hi.le)
  have hc : Continuous (ruleVector (J := J)) := by unfold ruleVector; fun_prop
  exact ((hc.tendsto d).comp (lowerAt_limit d j)).congr'
    (h.implementation.mono fun _ he => he.2.1.sales_eq.symm)

theorem mixed_limits (h : RecoveryIndex M d j) (s : Fraction) :
    Tendsto (mixedProfit M s ∘ lowerAt d j) (𝓝[>] (0:ℝ)) (𝓝 (mixedValue M s)) := by
  apply ((h.limits.2.const_mul (s:ℝ)).add_const ((1-(s:ℝ))*fineValue M)).congr'
  filter_upwards [Ioo_mem_nhdsGT h.present] with ε he
  simp only [Function.comp_apply,mixedProfit_eq,h.fine_exact he]

end RecoveryIndex
end CQL.Prominence
