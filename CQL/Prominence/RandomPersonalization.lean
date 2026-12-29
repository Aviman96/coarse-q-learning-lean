module

public import CQL.Prominence.RandomGeneral
public import CQL.Prominence.RandomShares
public import CQL.Prominence.RandomMixedExamples

/-! December G.7, lines 7674–7681. Withholding low-product prominence
only from the fine type preserves its profit and restores competitor
access. All quantities are evaluated after both fixed-rule limits. -/
@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence.Uncapped
variable {J : ℕ}

def withholdLow (M : Market J) (p : Rule J) : Rule J :=
  fun i => if M.product i < M.outside then 0 else p i

def lowFrequency (M : Market J) (p : Rule J) : ℝ :=
  mean fun i => if M.product i < M.outside then (p i : ℝ) else 0

theorem personalized_gain (M : Market J) (p : Rule J) :
    let q := withholdLow M p
    fineSales M q none = fineSales M p none ∧ fineProfit M q = fineProfit M p ∧
    fineCompetitor M q = fineCompetitor M p + lowFrequency M p ∧
    fineOutside M q = fineOutside M p - lowFrequency M p ∧
    fineLimitWelfare M q =
      fineLimitWelfare M p + (M.competitor-M.outside)*lowFrequency M p := by
  let q := withholdLow M p
  have sales : fineSales M q none = fineSales M p none :=
    fineSales_independent_below M q p (fun i hi => ite_eq_right hi.not_gt)
  have c : fineCompetitor M q = fineCompetitor M p + lowFrequency M p := by
    rw [fineCompetitor,fineCompetitor,lowFrequency,← mean_add]
    apply congrArg mean
    funext i
    by_cases h : M.product i < M.outside
    · rw [fine_low_rate M i h]
      simp [q,withholdLow,h]
    simp [q,withholdLow,h]
  have o : fineOutside M q = fineOutside M p - lowFrequency M p := by
    rw [fineOutside,fineOutside,lowFrequency,← mean_sub]
    apply congrArg mean
    funext i
    by_cases h : M.product i < M.outside
    · rw [fine_low_rate M i h]
      simp [q,withholdLow,h]
    simp [q,withholdLow,h]
  refine ⟨sales,congrArg (profit M) sales,c,o,?_⟩
  change welfare M (fineSales M q none) (fineCompetitor M q) (fineOutside M q) =
    welfare M (fineSales M p none) (fineCompetitor M p) (fineOutside M p) + _
  rw [sales,c,o,welfare,welfare]
  ring

theorem personalized_implementation {M : Market J} {d : Rule J} {j : Fin J}
    (h : RecoveryIndex M d j) {ε : ℝ} (he : ε ∈ Ioo 0 (d j : ℝ)) :
    let p := lowerAt d j ε
    let q := withholdLow M p
    fineProfit M q = fineValue M ∧ (∀ i, M.product i < M.outside → q i = 0) ∧
    fineLimitWelfare M p < fineLimitWelfare M q := by
  let p := lowerAt d j ε
  obtain ⟨_,profit_eq,_,_,gain⟩ := personalized_gain M p
  have pos : 0 < lowFrequency M p := by
    apply div_pos _ M.card_pos
    apply Finset.sum_pos'
    · intro i _
      exact ite_nonneg (p i).2.1 le_rfl
    refine ⟨j,Finset.mem_univ _,?_⟩
    rw [ite_eq_left h.deficit,(h.adjust he).1]
    exact sub_pos.mpr he.2
  exact ⟨profit_eq.trans (h.fine_exact he),fun _ hi => ite_eq_left hi,
    gain.symm ▸ lt_add_of_pos_right _ (mul_pos (sub_pos.mpr M.outside_lt_competitor) pos)⟩

end CQL.Prominence.Uncapped
