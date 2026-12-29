module

public import CQL.Prominence.CapDirectRecovery

/-! G.9: actual policy least upper bound, the two attained linear-program maxima,
and the zero-frequency cap, November manuscript pp. 115–117. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def cappedRules (ρ : Fraction) : Set (Rule J) := {p | frequency p ≤ (ρ:ℝ)}
def capProfit (M : Market J) (p : Rule J) : ℝ := profit M (limitSales M p)
def capWelfare (M : Market J) (p : Rule J) : ℝ := welfare M (limitSales M p) (limitCompetitor M p) (limitOutside M p)
def directValue (M : Market J) (ρ : Fraction) : ℝ := sSup (profit M '' cappedDirect M ρ)
def competitorValue (M : Market J) (ρ : Fraction) : ℝ := sSup (profit M '' cappedCompetitor M ρ)
def capValue (M : Market J) (ρ : Fraction) : ℝ := sSup (capProfit M '' cappedRules ρ)

@[simp] theorem frequency_zero_rule : frequency (0 : Rule J) = 0 := by simp [frequency,mean]
@[simp] theorem limitSales_zero_rule (M : Market J) : limitSales M 0 = 0 := zero_sales_at_endpoints M 0 (.inl frequency_zero_rule)
@[simp] theorem profit_zero_sales (M : Market J) : profit M 0 = 0 := by simp [profit,mean]
@[simp] theorem capProfit_zero (M : Market J) : capProfit M 0 = 0 := by simp [capProfit]

theorem zero_mem_cappedRules (ρ : Fraction) : (0 : Rule J) ∈ cappedRules ρ := by
  change frequency (0 : Rule J) ≤ (ρ:ℝ)
  simpa only [frequency_zero_rule] using ρ.property.1

theorem zero_mem_cappedDirect (M : Market J) (ρ : Fraction) : 0 ∈ cappedDirect M ρ :=
  ⟨(zero_mem_feasibleSales M).1,by simpa using mul_nonneg M.card_pos.le ρ.2.1,(zero_mem_feasibleSales M).2⟩

theorem zero_mem_cappedCompetitor (M : Market J) (ρ : Fraction) : 0 ∈ cappedCompetitor M ρ :=
  ⟨(zero_mem_feasibleSales M).1,surplus_zero _ _,fun _ => by simpa using mul_nonneg M.card_pos.le ρ.2.1⟩

@[fun_prop] theorem continuous_cap_objective (M : Market J) : Continuous (profit M) := by unfold profit mean; fun_prop

theorem compact_cappedDirect (M : Market J) (ρ : Fraction) : IsCompact (cappedDirect M ρ) := by
  have eq : cappedDirect M ρ = feasibleSales M ∩ {d | mean d ≤ (ρ:ℝ)} := by
    ext d
    exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,(direct_frequency_iff M ρ d).mpr h.2.1⟩,
      fun h => ⟨h.1.1,(direct_frequency_iff M ρ d).mp h.2,h.1.2⟩⟩
  apply (isCompact_Icc (α := Fin J → ℝ) (a := 0) (b := 1)).of_isClosed_subset
  · rw [eq]
    exact (feasibleSales_closed M).inter (isClosed_le continuous_stateMean continuous_const)
  · exact fun _ h => ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩

theorem compact_cappedCompetitor (M : Market J) (ρ : Fraction) : IsCompact (cappedCompetitor M ρ) := by
  let plane : Set (Fin J → ℝ) := {d | surplus M M.competitor d = 0}
  let half (i : Fin J) : Set (Fin J → ℝ) := {d | (∑ j, d j) - ((J:ℝ)-(J:ℝ)*ρ)*d i ≤ (J:ℝ)*ρ}
  have eq : cappedCompetitor M ρ = Icc (0:Fin J → ℝ) 1 ∩ (plane ∩ ⋂ i, half i) := by
    ext d
    simp only [cappedCompetitor,plane,half,mem_inter_iff,mem_iInter,mem_ofPred_eq,mem_Icc]
    exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2⟩,
      fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [eq]
  apply isCompact_Icc.inter_right
  apply (isClosed_eq (continuous_surplus M M.competitor) continuous_const).inter
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem direct_maximum (M : Market J) (ρ : Fraction) : IsGreatest (profit M '' cappedDirect M ρ) (directValue M ρ) :=
  ((compact_cappedDirect M ρ).image (continuous_cap_objective M)).isGreatest_sSup (Nonempty.image _ ⟨0,zero_mem_cappedDirect M ρ⟩)

theorem competitor_maximum (M : Market J) (ρ : Fraction) : IsGreatest (profit M '' cappedCompetitor M ρ) (competitorValue M ρ) :=
  ((compact_cappedCompetitor M ρ).image (continuous_cap_objective M)).isGreatest_sSup (Nonempty.image _ ⟨0,zero_mem_cappedCompetitor M ρ⟩)

theorem cap_value_lub (M : Market J) (ρ : Fraction) : IsLUB (capProfit M '' cappedRules ρ) (capValue M ρ) := by
  refine isLUB_csSup (Nonempty.image _ ⟨0,zero_mem_cappedRules ρ⟩) ?_
  refine ⟨max (directValue M ρ) (competitorValue M ρ),?_⟩
  rintro _ ⟨p,hp,rfl⟩
  rcases capped_actual_sales M ρ p hp with h|h
  · exact ((direct_maximum M ρ).2 ⟨_,h,rfl⟩).trans (le_max_left _ _)
  · exact ((competitor_maximum M ρ).2 ⟨_,h,rfl⟩).trans (le_max_right _ _)

theorem capProfit_le_value (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ) : capProfit M p ≤ capValue M ρ :=
  (cap_value_lub M ρ).1 ⟨p,hp,rfl⟩

theorem cap_value_nonnegative (M : Market J) (ρ : Fraction) : 0 ≤ capValue M ρ := by
  simpa using capProfit_le_value M ρ 0 (zero_mem_cappedRules _)

theorem rule_zero_cap (M : Market J) (p : Rule J) : p ∈ cappedRules 0 ↔ p = 0 := by
  constructor
  · intro h
    have freq : frequency p = 0 := le_antisymm h (frequency_nonneg p)
    exact funext fun i => Subtype.ext ((frequency_eq_zero_iff M p).mp freq i)
  · rintro rfl; exact zero_mem_cappedRules _

theorem direct_zero_cap (M : Market J) : cappedDirect M 0 = {0} := by
  ext d
  constructor
  · intro h
    by_contra hn
    have pos := sale_sum_pos (fun i => (h.1 i).1) hn
    exact pos.not_ge (by simpa using h.2.1)
  · rintro rfl; exact zero_mem_cappedDirect _ _

theorem competitor_zero_cap (M : Market J) : cappedCompetitor M 0 = {0} := by
  ext d
  constructor
  · intro h
    obtain ⟨_,p,hp,_,sales,_⟩ := capped_competitor_recovery M 0 d h
    rw [(rule_zero_cap M p).mp hp,limitSales_zero_rule] at sales
    exact sales.symm
  · rintro rfl; exact zero_mem_cappedCompetitor _ _

theorem cap_zero_values (M : Market J) : directValue M 0 = 0 ∧ competitorValue M 0 = 0 ∧ capValue M 0 = 0 := by
  have rules : cappedRules (J:=J) 0 = {0} := Set.ext (rule_zero_cap M)
  simp [directValue,competitorValue,capValue,direct_zero_cap,competitor_zero_cap,rules]

/-- The actual cap objective is the larger of the two attained program values. -/
theorem cap_value_eq_max (M : Market J) (ρ : Fraction) : capValue M ρ = max (directValue M ρ) (competitorValue M ρ) := by
  apply le_antisymm
  · apply (cap_value_lub M ρ).2
    rintro _ ⟨p,hp,rfl⟩
    rcases capped_actual_sales M ρ p hp with h|h
    · exact ((direct_maximum M ρ).2 ⟨_,h,rfl⟩).trans (le_max_left _ _)
    · exact ((competitor_maximum M ρ).2 ⟨_,h,rfl⟩).trans (le_max_right _ _)
  · apply max_le
    · obtain ⟨d,hd,profit_eq⟩ := (direct_maximum M ρ).1
      by_cases zero : (ρ:ℝ) = 0
      · have ze : ρ = 0 := Subtype.ext zero
        rw [ze,(cap_zero_values M).1,(cap_zero_values M).2.2]
      obtain ⟨p,hs,hl⟩ := capped_direct_approximation M ρ (lt_of_le_of_ne ρ.2.1 (Ne.symm zero)) d hd
      rw [← profit_eq]
      exact le_of_tendsto (((continuous_cap_objective M).tendsto d).comp hl)
        (.of_forall fun n => capProfit_le_value M ρ (p n) (hs n).1)
    · obtain ⟨d,hd,profit_eq⟩ := (competitor_maximum M ρ).1
      obtain ⟨_,p,hp,_,he,_⟩ := capped_competitor_recovery M ρ d hd
      rw [← profit_eq,← he]
      exact capProfit_le_value M ρ p hp

end CQL.Prominence
