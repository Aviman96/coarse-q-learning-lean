module

public import CQL.Prominence.FineLimits
public import CQL.Prominence.SparseOptima

/-! December G.7, (G.20)–(G.23). The exact finest-partition maximizers
and the unique least frequent rule, including both ties and zero margins. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def fineProfit (M : Market J) (p : Rule J) : ℝ := profit M (fineSales M p none)

def fineValue (M : Market J) : ℝ :=
  mean fun i => M.margin i * fineLimitRate (M.product i) M.outside

def fineRequired (M : Market J) (i : Fin J) : Prop :=
  0 < M.margin i ∧ M.outside ≤ M.product i ∧ M.product i ≤ M.competitor

def fineSelector (M : Market J) : Rule J :=
  fun i => if 0 < M.margin i ∧ M.outside ≤ M.product i ∧ M.product i ≤ M.competitor then 1 else 0

def fineGain (M : Market J) (i : Fin J) : ℝ :=
  M.margin i * ((fineRates M i none).1 - (fineRates M i none).2)

theorem fineValue_formula (M : Market J) :
    fineValue M =
      ((∑ i ∈ Finset.univ.filter (fun i => M.outside < M.product i), M.margin i) +
        (1/2) * ∑ i ∈ Finset.univ.filter (fun i => M.outside = M.product i), M.margin i) / J := by
  rw [fineValue,mean,Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy M.outside (M.product i) with h|h|h
  · simp [fineLimitRate,h,h.ne]
  · simp [fineLimitRate,h,mul_comm]
  simp [fineLimitRate,h.not_gt,h.ne']

theorem fineSales_below (M : Market J) (p : Rule J) (i : Fin J)
    (hi : M.product i < M.outside) : fineSales M p none i = 0 := by
  have hc := hi.trans M.outside_lt_competitor
  simp [fineSales,sales,fineRates,fineLimitRate,hi.not_gt,hi.ne',hc.not_gt,hc.ne']

theorem fineSales_independent_below (M : Market J) (p q : Rule J)
    (same : ∀ i, M.outside ≤ M.product i → p i = q i) :
    fineSales M p none = fineSales M q none := by
  funext i
  rcases lt_or_ge (M.product i) M.outside with hi|hi
  · rw [fineSales_below M p i hi,fineSales_below M q i hi]
  simp only [fineSales,sales,same i hi]

theorem fineGain_sign (M : Market J) (i : Fin J) :
    0 ≤ fineGain M i ∧ (0 < fineGain M i ↔ fineRequired M i) := by
  have ho := M.outside_lt_competitor
  have hm := M.margin_nonneg i
  rcases lt_trichotomy M.outside (M.product i) with h|h|h
  · rcases lt_trichotomy M.competitor (M.product i) with g|g|g
    · simp [fineGain,fineRates,fineLimitRate,fineRequired,h,g,g.not_ge]
    · simp [fineGain,fineRates,fineLimitRate,fineRequired,← g,ho,ho.le]
      constructor
      · norm_num
        linarith
      constructor <;> intro hx <;> norm_num at hx ⊢ <;> linarith
    simp [fineGain,fineRates,fineLimitRate,fineRequired,h,h.le,g.not_gt,g.ne',g.le,hm]
  · simp [fineGain,fineRates,fineLimitRate,fineRequired,← h,ho.not_gt,ho.ne',ho.le]
    exact hm
  have g := h.trans ho
  simp [fineGain,fineRates,fineLimitRate,fineRequired,h.not_gt,h.not_ge,h.ne',g.not_gt,g.ne']

theorem fineProfit_gap (M : Market J) (p : Rule J) :
    fineValue M - fineProfit M p = mean fun i => fineGain M i * (1-(p i : ℝ)) := by
  rw [fineValue,fineProfit,profit,← mean_sub]
  congr 1
  funext i
  simp only [fineGain,fineSales,fineRates,sales]
  ring

theorem fineProfit_le (M : Market J) (p : Rule J) : fineProfit M p ≤ fineValue M := by
  rw [← sub_nonneg,fineProfit_gap]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (fineGain_sign M i).1 (sub_nonneg.mpr (p i).2.2)) M.card_pos.le

theorem fineProfit_eq_iff (M : Market J) (p : Rule J) :
    fineProfit M p = fineValue M ↔ ∀ i, fineRequired M i → (p i : ℝ) = 1 := by
  rw [eq_comm,← sub_eq_zero,fineProfit_gap,mean_eq_zero_iff_of_nonneg M _
    (fun i => mul_nonneg (fineGain_sign M i).1 (sub_nonneg.mpr (p i).2.2))]
  constructor
  · intro h i req
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h i)).resolve_left
      ((fineGain_sign M i).2.mpr req).ne')).symm
  intro h i
  by_cases req : fineRequired M i
  · rw [h i req,sub_self,mul_zero]
  have z := le_antisymm (le_of_not_gt (mt (fineGain_sign M i).2.mp req)) (fineGain_sign M i).1
  rw [z,zero_mul]

theorem fineProfit_of_full (M : Market J) (p : Rule J)
    (h : ∀ i, M.outside ≤ M.product i → (p i : ℝ) = 1) : fineProfit M p = fineValue M :=
  (fineProfit_eq_iff M p).2 fun i hi => h i hi.2.1

theorem fineSelector_optimal (M : Market J) : fineProfit M (fineSelector M) = fineValue M :=
  (fineProfit_eq_iff M _).2 fun i hi => by
    unfold fineRequired at hi
    simp [fineSelector,hi]

theorem fineSelector_le (M : Market J) {p : Rule J} (hp : fineProfit M p = fineValue M)
    (i : Fin J) : (fineSelector M i : ℝ) ≤ (p i : ℝ) := by
  unfold fineSelector
  split
  · rename_i h
    exact ((fineProfit_eq_iff M p).1 hp i h).ge
  exact (p i).2.1

/-- Among all exact maximizers every different rule uses more prominence. -/
theorem fineSelector_unique (M : Market J) {p : Rule J} (hp : fineProfit M p = fineValue M)
    (ne : p ≠ fineSelector M) : frequency (fineSelector M) < frequency p := by
  apply div_lt_div_of_pos_right _ M.card_pos
  apply Finset.sum_lt_sum (fun i _ => fineSelector_le M hp i)
  by_contra! h
  exact ne (funext fun i => Subtype.ext (le_antisymm (h i (Finset.mem_univ _))
    (fineSelector_le M hp i)))

theorem fine_selected_iff (M : Market J) (p : Rule J) :
    selectedMax (fineProfit M) none p ↔ p = fineSelector M := by
  have opt : policyMax (fineProfit M) none (fineSelector M) :=
    ⟨trivial,fun q _ => (fineProfit_le M q).trans_eq (fineSelector_optimal M).symm⟩
  have val (q) (h : policyMax (fineProfit M) none q) : fineProfit M q = fineValue M :=
    le_antisymm (fineProfit_le M q) ((fineSelector_optimal M).ge.trans (h.2 _ trivial))
  constructor
  · intro h
    exact by_contra fun ne => (fineSelector_unique M (val p h.1) ne).not_ge (h.2 _ opt)
  rintro rfl
  refine ⟨opt,fun q h => ?_⟩
  rcases eq_or_ne q (fineSelector M) with hq|hq
  · rw [hq]
  exact (fineSelector_unique M (val q h) hq).le

end CQL.Prominence
