module

public import CQL.Prominence.RandomSales
public import CQL.Prominence.CapOutcomes

/-! December G.5–G.8. Distinguish the outside tie from its strict
one-sided approximation using the actual fixed-rule limit table. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def promotedOnly (M : Market J) (p : Rule J) : Prop :=
  0 < frequency p ∧ frequency p < 1 ∧ M.outside < promotedMean M p ∧
  promotedMean M p < M.competitor

theorem promotedOnly.rates {M : Market J} {p : Rule J} (h : promotedOnly M p) :
    limitRates M p = ⟨promotedMean M p,1,0⟩ :=
  limitRates_of_promotedMean_le h.1 h.2.1 h.2.2.1 h.2.2.2.le

theorem promotedOnly.sales_eq {M : Market J} {p : Rule J} (h : promotedOnly M p) :
    limitSales M p = ruleVector p := by
  funext i
  simp [limitSales,h.rates,sales,ruleVector]

theorem promotedOnly.shares {M : Market J} {p : Rule J} (h : promotedOnly M p) :
    limitCompetitor M p = 1 - frequency p ∧ limitOutside M p = 0 := by
  simp [limitCompetitor,limitOutside,h.rates]

theorem tie_promoted_sales (M : Market J) (p : Rule J) (ht : 0 < frequency p)
    (hu : frequency p < 1) (ha : promotedMean M p = M.outside) :
    limitRates M p = ⟨M.outside,1/2,0⟩ ∧ limitSales M p = fun i => (p i : ℝ)/2 := by
  have eq : limitRates M p = ⟨M.outside,1/2,0⟩ := by
    simp [limitRates,ht.ne',hu.ne,ha]
  exact ⟨eq,funext fun i => by simp [limitSales,eq,sales,div_eq_mul_inv]⟩

/-- An open condition on sales that recovers the policy itself. -/
theorem promotedOnly_of_sales (M : Market J) (p : Rule J) (i : Fin J)
    (hh : 1/2 < limitSales M p i) (hs : surplus M M.competitor (limitSales M p) < 0) :
    promotedOnly M p := by
  have ne : limitSales M p ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have ht := lt_of_le_of_ne (frequency_nonneg p) fun hz =>
    ne (limitSales_endpoint (Or.inl hz.symm))
  have hu := lt_of_le_of_ne (frequency_le_one M p) fun hz =>
    ne (limitSales_endpoint (Or.inr hz))
  have ho : M.outside < promotedMean M p := by
    rcases lt_trichotomy (promotedMean M p) M.outside with lo|eq|hi
    · exact (ne (limitSales_of_promotedMean_lt lo)).elim
    · rw [(tie_promoted_sales M p ht hu eq).2] at hh
      linarith [(p i).2.2]
    exact hi
  refine ⟨ht,hu,ho,?_⟩
  have vn : (limitRates M p).valuation ≠ M.competitor := by
    intro eq
    rw [limit_surplus_value,eq,sub_self,zero_mul,mul_zero] at hs
    exact (lt_irrefl _ hs)
  rcases lt_trichotomy (promotedMean M p) M.competitor with lo|eq|hi
  · exact lo
  · exact (vn (by rw [limitRates_of_promotedMean_le ht hu ho eq.le]; exact eq)).elim
  exact (vn (by rw [limitRates_of_promotedMean_gt ht hu hi])).elim

theorem binding_competitor_negative (M : Market J) {d : Fin J → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hn : d ≠ 0) (hb : surplus M M.outside d = 0) :
    surplus M M.competitor d < 0 := by
  rw [outside_surplus_eq] at hb
  linarith only [hb,mul_pos (sub_pos.mpr M.outside_lt_competitor) (sale_sum_pos hd hn)]

/-- Strictly positive margins force saturation even at a payoff tie with O. -/
theorem random_optimizer_full (M : Market J) (hm : ∀ i, 0 < M.margin i)
    {d : Fin J → ℝ} (hd : d ∈ randomSales M) (hv : profit M d = randomValue M)
    (i : Fin J) (hi : M.outside ≤ M.product i) : d i = 1 := by
  let z : Fin J → ℝ := fun k => if M.outside ≤ M.product k then 1 else d k
  have inc : d ≤ z := fun k => by unfold z; split; exact (hd.1 k).2; exact le_rfl
  have hz : z ∈ randomSales M := by
    refine ⟨fun k => ⟨(hd.1 k).1.trans (inc k),?_⟩,hd.2.trans ?_⟩
    · unfold z
      split
      · exact le_rfl
      exact (hd.1 k).2
    · apply Finset.sum_le_sum
      intro k _
      by_cases h : M.outside ≤ M.product k
      · exact mul_le_mul_of_nonneg_left (inc k) (sub_nonneg.mpr h)
      simp [z,h]
  refine le_antisymm (hd.1 i).2 (le_of_not_gt fun h => ?_)
  have lt := profit_strict_of_positive M hm inc ⟨i,by simpa [z,hi] using h⟩
  exact lt.not_ge (((random_program_maximum M).2 ⟨z,hz,rfl⟩).trans_eq hv.symm)

/-- G.5. Strict positive margins preclude attainment by any stationary rule. -/
theorem random_nonattainment (M : Market J) (hm : ∀ i, 0 < M.margin i) (p : Rule J) :
    randomProfit M p < randomValue M := by
  refine lt_of_le_of_ne ((random_value_lub M).1 ⟨p,rfl⟩) fun hv => ?_
  have hd := random_sales_feasible M p
  have hb := random_optimizer_binds M hm hd hv
  obtain ⟨i,hi⟩ := M.some_above_outside
  have one := random_optimizer_full M hm hd hv i hi.le
  have hn : limitSales M p ≠ 0 := by intro eq; simp [eq] at one
  have hc := binding_competitor_negative M (fun k => (hd.1 k).1) hn hb
  have h := promotedOnly_of_sales M p i (by rw [one]; norm_num) hc
  rw [h.sales_eq,surplus_rule,surplusMoment_eq_frequency M _ p h.1] at hb
  exact (mul_pos M.card_pos (mul_pos h.1 (sub_pos.mpr h.2.2.1))).ne' hb

end CQL.Prominence
