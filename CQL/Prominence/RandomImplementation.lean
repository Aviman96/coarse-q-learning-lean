module

public import CQL.Prominence.RandomKnapsack
public import CQL.Prominence.RandomRegimes

/-! December G.5, (G.18). Vary a fixed deficit state by a positive
real amount. All outcomes use the fixed-rule high-sensitivity evaluation. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def clipFraction (t : ℝ) : Fraction :=
  ⟨min 1 (max 0 t),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clipFraction_val {t : ℝ} (ht : t ∈ Icc 0 1) : (clipFraction t : ℝ) = t := by
  simp [clipFraction,max_eq_right ht.1,min_eq_right ht.2]

@[fun_prop] theorem continuous_clipFraction : Continuous clipFraction := by
  unfold clipFraction
  fun_prop

def lowerAt (d : Rule J) (j : Fin J) (ε : ℝ) : Rule J :=
  fun i => if i = j then clipFraction ((d j : ℝ) - ε) else d i

theorem lowerAt_other (d : Rule J) (j : Fin J) (ε : ℝ) (i : Fin J) (h : i ≠ j) :
    lowerAt d j ε i = d i := ite_eq_right h

theorem lowerAt_self (d : Rule J) (j : Fin J) {ε : ℝ} (he : ε ∈ Icc 0 (d j : ℝ)) :
    (lowerAt d j ε j : ℝ) = (d j : ℝ) - ε := by
  rw [lowerAt,ite_eq_left rfl]
  exact clipFraction_val ⟨sub_nonneg.mpr he.2,(sub_le_self _ he.1).trans (d j).2.2⟩

theorem lowerAt_limit (d : Rule J) (j : Fin J) :
    Tendsto (lowerAt d j) (𝓝[>] (0:ℝ)) (𝓝 d) := by
  have hc : Continuous (lowerAt d j) := by
    apply continuous_pi
    intro i
    by_cases h : i = j
    · simp only [lowerAt,h,ite_true]
      fun_prop
    simp only [lowerAt,ite_eq_right h]
    exact continuous_const
  have zero : lowerAt d j 0 = d := by
    funext i
    by_cases h : i = j
    · subst i
      exact Subtype.ext ((lowerAt_self d j ⟨le_rfl,(d j).2.1⟩).trans (sub_zero _))
    exact lowerAt_other d j 0 i h
  simpa only [zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem lowerAt_weight (d : Rule J) (j : Fin J) {ε : ℝ} (he : ε ∈ Icc 0 (d j : ℝ))
    (w : Fin J → ℝ) :
    (∑ i, w i * ruleVector (lowerAt d j ε) i) = (∑ i, w i * ruleVector d i) - ε * w j := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun i => w i * ruleVector d i) (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl (g := fun i => w i * ruleVector d i)
    (fun i hi => by rw [ruleVector, lowerAt_other d j ε i (Finset.ne_of_mem_erase hi)]; rfl)]
  change _ + w j * (lowerAt d j ε j : ℝ) + ε * w j = _ + w j * (d j : ℝ)
  rw [lowerAt_self d j he]
  ring

theorem promotedOnly_of_surplus (M : Market J) (p : Rule J)
    (ho : 0 < surplus M M.outside (ruleVector p))
    (hc : surplus M M.competitor (ruleVector p) < 0) : promotedOnly M p := by
  obtain ⟨q,hq,ht,hu,ha,_⟩ := open_sales_implementation M _ (fun i => (p i).2) ho hc
  have eq : q = p := funext fun i => Subtype.ext (congrFun hq i)
  exact eq ▸ (show promotedOnly M q from ⟨ht,hu,ha⟩)

theorem binding_policy (M : Market J) (p : Rule J) (hn : ruleVector p ≠ 0)
    (hb : surplus M M.outside (ruleVector p) = 0) :
    0 < frequency p ∧ frequency p < 1 ∧ promotedMean M p = M.outside ∧
    limitRates M p = ⟨M.outside,1/2,0⟩ ∧ limitSales M p = fun i => (p i : ℝ)/2 := by
  have ht := lt_of_le_of_ne (frequency_nonneg p) fun h =>
    hn (funext ((frequency_eq_zero_iff M p).mp h.symm))
  have hu := lt_of_le_of_ne (frequency_le_one M p) fun h => by
    have eq : ruleVector p = 1 := funext ((frequency_eq_one_iff M p).mp h)
    rw [eq] at hb
    exact (negative_all_sales M).ne hb
  rw [surplus_rule,surplusMoment_eq_frequency M _ p ht] at hb
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left M.card_pos.ne')).resolve_left ht.ne')
  exact ⟨ht,hu,ha,tie_promoted_sales M p ht hu ha⟩

/-- Conditions needed for the perturbation. Any included lower state can
be chosen if all coordinates are integral. -/
structure RecoveryIndex (M : Market J) (d : Rule J) (j : Fin J) : Prop where
  deficit : M.product j < M.outside
  present : 0 < (d j : ℝ)
  binary : ∀ i, i ≠ j → (d i : ℝ) = 0 ∨ (d i : ℝ) = 1
  binding : surplus M M.outside (ruleVector d) = 0
  optimal : profit M (ruleVector d) = randomValue M
  full : ∀ i, M.outside ≤ M.product i → (d i : ℝ) = 1

variable {M : Market J} {d : Rule J} {j : Fin J}

theorem GreedySales.recovery (h : GreedySales M d j) : RecoveryIndex M d j :=
  ⟨h.deficit,h.present,h.binary,h.binding,h.optimal,h.full⟩

namespace RecoveryIndex

theorem ne_zero (h : RecoveryIndex M d j) : ruleVector d ≠ 0 :=
  fun eq => h.present.ne' (congrFun eq j)

theorem adjust (h : RecoveryIndex M d j) {ε : ℝ} (he : ε ∈ Ioo 0 (d j : ℝ)) :
    (lowerAt d j ε j : ℝ) = (d j : ℝ) - ε ∧
    (∀ i, i ≠ j → lowerAt d j ε i = d i) ∧ fractionalCount (lowerAt d j ε) ≤ 1 ∧
    (∀ i, M.outside ≤ M.product i → (lowerAt d j ε i : ℝ) = 1) ∧
    surplus M M.outside (ruleVector (lowerAt d j ε)) = ε * shortfall M j ∧
    0 < surplus M M.outside (ruleVector (lowerAt d j ε)) := by
  have s : surplus M M.outside (ruleVector (lowerAt d j ε)) = ε * shortfall M j := by
    rw [surplus,lowerAt_weight d j (Ioo_subset_Icc_self he)]
    change surplus M M.outside (ruleVector d) - _ = _
    rw [h.binding,shortfall]
    ring
  refine ⟨lowerAt_self d j (Ioo_subset_Icc_self he),lowerAt_other d j ε,
    fractionalCount_of_binary_elsewhere (j := j) ?_,?_,s,s.symm ▸ mul_pos he.1 (sub_pos.mpr h.deficit)⟩
  · intro i ne
    rw [lowerAt_other d j ε i ne]
    exact h.binary i ne
  · intro i hi
    have ne : i ≠ j := by rintro rfl; exact hi.not_gt h.deficit
    rw [lowerAt_other d j ε i ne,h.full i hi]

theorem implementation (h : RecoveryIndex M d j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 (d j : ℝ) ∧ promotedOnly M (lowerAt d j ε) ∧
      randomValue M - randomProfit M (lowerAt d j ε) = ε * M.margin j / J := by
  have hs := binding_competitor_negative M (fun i => (d i).2.1) h.ne_zero h.binding
  have hc : Continuous (fun p : Rule J => surplus M M.competitor (ruleVector p)) := by
    unfold ruleVector
    fun_prop
  filter_upwards [Ioo_mem_nhdsGT h.present,
    ((hc.tendsto d).comp (lowerAt_limit d j)).eventually_lt_const hs] with ε he lt
  have ho := (h.adjust he).2.2.2.2.2
  have reg := promotedOnly_of_surplus M _ ho lt
  refine ⟨he,reg,?_⟩
  rw [← h.optimal,randomProfit,reg.sales_eq,profit,profit,mean,mean,
    lowerAt_weight d j (Ioo_subset_Icc_self he)]
  ring

theorem limits (h : RecoveryIndex M d j) :
    Tendsto (fun ε => (limitRates M (lowerAt d j ε)).valuation) (𝓝[>] (0:ℝ)) (𝓝 M.outside) ∧
    Tendsto (randomProfit M ∘ lowerAt d j) (𝓝[>] (0:ℝ)) (𝓝 (randomValue M)) := by
  obtain ⟨ht,_,ha,_⟩ := binding_policy M d h.ne_zero h.binding
  have hlim := lowerAt_limit d j
  have meanLimit := ((continuous_promotedMass M).tendsto d).comp hlim
  have freqLimit := (continuous_frequency.tendsto d).comp hlim
  have val : Tendsto (promotedMean M ∘ lowerAt d j) (𝓝[>] (0:ℝ)) (𝓝 (promotedMean M d)) :=
    meanLimit.div freqLimit ht.ne'
  rw [ha] at val
  have hc : Continuous (fun p : Rule J => profit M (ruleVector p)) := by unfold ruleVector; fun_prop
  rw [← h.optimal]
  exact ⟨val.congr' (h.implementation.mono fun _ he => by simp only [Function.comp_apply,he.2.1.rates]),
    ((hc.tendsto d).comp hlim).congr' (h.implementation.mono fun _ he => by
      simp only [Function.comp_apply,randomProfit,he.2.1.sales_eq])⟩

end RecoveryIndex

/-- G.5 with one fixed coordinate across the entire approximating sequence. -/
theorem random_implementing_sequence (M : Market J) :
    ∃ (d : Rule J) (j : Fin J) (ε : ℕ → ℝ), GreedySales M d j ∧
      Tendsto ε atTop (𝓝[>] (0:ℝ)) ∧
      (∀ n, ε n ∈ Ioo 0 (d j : ℝ) ∧ fractionalCount (lowerAt d j (ε n)) ≤ 1 ∧
        promotedOnly M (lowerAt d j (ε n)) ∧
        (∀ i, M.outside ≤ M.product i → (lowerAt d j (ε n) i : ℝ) = 1)) ∧
      Tendsto (fun n => (limitRates M (lowerAt d j (ε n))).valuation) atTop (𝓝 M.outside) ∧
      Tendsto (fun n => randomProfit M (lowerAt d j (ε n))) atTop (𝓝 (randomValue M)) := by
  obtain ⟨d,j,h⟩ := greedySales_exists M
  obtain ⟨ε,he,ha⟩ := exists_seq_forall_of_frequently h.recovery.implementation.frequently
  refine ⟨d,j,ε,h,he,fun n => ?_,h.recovery.limits.1.comp he,h.recovery.limits.2.comp he⟩
  have step := (h.recovery.adjust (ha n).1).2.2
  exact ⟨(ha n).1,step.1,(ha n).2.1,step.2.1⟩

end CQL.Prominence
