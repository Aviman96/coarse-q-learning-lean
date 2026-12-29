module

public import CQL.Prominence.SalesClosure
public import CQL.Prominence.SparseOptima

/-! The two closed capped sales programs and the exact recovery on the competitor face.
Appendix G.9, equations (G.32)–(G.35), November manuscript pp. 115–116. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def cappedDirect (M : Market J) (ρ : Fraction) : Set (Fin J → ℝ) :=
  {d | (∀ i, d i ∈ Icc 0 1) ∧ (∑ i, d i) ≤ (J:ℝ)*ρ ∧
    0 ≤ surplus M M.outside d ∧ surplus M M.competitor d ≤ 0}

def cappedCompetitor (M : Market J) (ρ : Fraction) : Set (Fin J → ℝ) :=
  {d | (∀ i, d i ∈ Icc 0 1) ∧ surplus M M.competitor d = 0 ∧
    ∀ i, (∑ j, d j) - ((J:ℝ)-(J:ℝ)*ρ)*d i ≤ (J:ℝ)*ρ}

theorem direct_frequency_iff (M : Market J) (ρ : Fraction) (d : Fin J → ℝ) :
    mean d ≤ (ρ:ℝ) ↔ (∑ i, d i) ≤ (J:ℝ)*ρ := by
  unfold mean
  rw [div_le_iff₀ M.card_pos,mul_comm (ρ:ℝ)]

theorem competitor_feasibleSales (M : Market J) (ρ : Fraction) {d : Fin J → ℝ} (hd : d ∈ cappedCompetitor M ρ) :
    d ∈ feasibleSales M := by
  refine ⟨hd.1,?_,hd.2.1.le⟩
  rw [outside_surplus_eq,hd.2.1,zero_add]
  exact mul_nonneg (sub_nonneg.mpr M.outside_lt_competitor.le) (Finset.sum_nonneg fun i _ => (hd.1 i).1)

theorem face_cap_iff (M : Market J) (ρ : Fraction) {d : Fin J → ℝ} (hd : d ∈ feasibleSales M) :
    faceFrequency M d ≤ (ρ:ℝ) ↔ ∀ i, (∑ j, d j) - ((J:ℝ)-(J:ℝ)*ρ)*d i ≤ (J:ℝ)*ρ := by
  let q := minSale M d
  have hq := sub_pos.mpr (minSale_lt_one M hd)
  have cap : 0 ≤ (J:ℝ)-(J:ℝ)*ρ := sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left ρ.2.2 M.card_pos.le)
  have scaled : faceFrequency M d ≤ (ρ:ℝ) ↔ (∑ j, d j) - ((J:ℝ)-(J:ℝ)*ρ)*q ≤ (J:ℝ)*ρ := by
    change (mean d-q)/(1-q) ≤ _ ↔ _
    rw [div_le_iff₀ hq]
    have he : (J:ℝ)*mean d = ∑ j, d j := by unfold mean; field_simp [M.card_pos.ne']
    constructor
    · intro h
      have hh := mul_le_mul_of_nonneg_left h M.card_pos.le
      linear_combination hh + he.symm.le
    · intro h
      apply (mul_le_mul_iff_right₀ M.card_pos).mp
      linear_combination h + he.le
  rw [scaled]
  constructor
  · intro hm i
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (minSale_le M d i) cap) _).trans hm
  · intro h
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨M.some_above_outside.choose⟩) d
    simpa only [q,minSale,he] using h i

theorem capped_actual_sales (M : Market J) (ρ : Fraction) (p : Rule J) (hp : frequency p ≤ (ρ:ℝ)) :
    limitSales M p ∈ cappedDirect M ρ ∨ limitSales M p ∈ cappedCompetitor M ρ := by
  obtain ⟨hd,ht⟩ := limitSales_feasible_and_frequency M p
  have h := ht.trans hp
  by_cases hc : surplus M M.competitor (limitSales M p) < 0
  · exact Or.inl ⟨hd.1,(direct_frequency_iff M ρ _).mp (by simpa [minimumFrequency,hc] using h),hd.2⟩
  · exact Or.inr ⟨hd.1,le_antisymm hd.2.2 (le_of_not_gt hc),
      (face_cap_iff M ρ hd).mp (by simpa [minimumFrequency,hc] using h)⟩

theorem zero_sales_at_endpoints (M : Market J) (p : Rule J) (h : frequency p = 0 ∨ frequency p = 1) : limitSales M p = 0 := by
  funext i
  simp [limitSales,limitRates,h,sales]

/-- The minimum-coordinate recovery realizes the original limiting rates and the least physical use frequency.
Both endpoints in the rule and both calibration subcases are explicit. -/
theorem capped_competitor_recovery (M : Market J) (ρ : Fraction) (d : Fin J → ℝ) (hd : d ∈ cappedCompetitor M ρ) :
    let q := minSale M d
    q < 1 ∧ ∃ p : Rule J, frequency p ≤ (ρ:ℝ) ∧ (∀ i, (p i:ℝ) = (d i-q)/(1-q)) ∧
      limitSales M p = d ∧ (limitRates M p).competitive = q ∧
      frequency p = ((∑ i, d i) - (J:ℝ)*q) / ((J:ℝ)*(1-q)) ∧
      (∀ r : Rule J, limitSales M r = d → frequency p ≤ frequency r) ∧
      (d = 0 → p = 0) ∧ (d ≠ 0 → 0 < frequency p ∧ frequency p < 1 ∧
        (q = 0 → promotedMean M p = M.competitor) ∧ (0 < q → M.competitor < promotedMean M p)) := by
  let q := minSale M d
  have hf := competitor_feasibleSales M ρ hd
  have h1 := minSale_lt_one M hf
  refine ⟨h1,?_⟩
  by_cases hz : d = 0
  · subst d
    have zf : frequency (0 : Rule J) = 0 := by simp [frequency,mean]
    refine ⟨0,zf.le.trans ρ.2.1,?_,zero_sales_at_endpoints M 0 (.inl zf),?_,?_,?_,fun _ => rfl,fun no => (no rfl).elim⟩
    · simp
    · simp [limitRates,zf]
    · simp [zf]
    · exact fun r _ => zf.le.trans (frequency_nonneg r)
  have hO : 0 < surplus M M.outside d := by
    rw [outside_surplus_eq,hd.2.1,zero_add]
    exact mul_pos (sub_pos.mpr M.outside_lt_competitor) (sale_sum_pos (fun i => (hd.1 i).1) hz)
  obtain ⟨p,hp,hs,ht⟩ := positive_surplus_implementation M d hf hO
  simp only [hd.2.1,lt_irrefl,ite_false] at hp ht
  have face : frequency p = faceFrequency M d := by simpa [minimumFrequency,hd.2.1] using ht
  have hp0 : 0 < frequency p := lt_of_le_of_ne (frequency_nonneg p) (fun he => hz (hs.symm.trans (zero_sales_at_endpoints M p (.inl he.symm))))
  have hp1 : frequency p < 1 := lt_of_le_of_ne (frequency_le_one M p) (fun he => hz (hs.symm.trans (zero_sales_at_endpoints M p (.inr he))))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨M.some_above_outside.choose⟩) d
  have qi : q = d i := hi
  have pi : (p i:ℝ) = 0 := by rw [hp i,← qi]; simp [q]
  have rate : (limitRates M p).competitive = q := by
    rw [qi,← hs]
    change _ = (p i:ℝ)*(limitRates M p).promoted + (1-(p i:ℝ))*(limitRates M p).competitive
    simp [pi]
  refine ⟨p,face.le.trans ((face_cap_iff M ρ hf).2 hd.2.2),hp,hs,rate,?_,?_,fun zero => (hz zero).elim,fun _ => ⟨hp0,hp1,?_,?_⟩⟩
  · rw [face,faceFrequency,mean]
    field_simp [M.card_pos.ne',(sub_pos.mpr h1).ne']
  · intro r hr
    rw [ht,← hr]
    exact (limitSales_feasible_and_frequency M r).2
  · intro hq
    have same : ruleVector p = d := funext fun j => by simpa [ruleVector,hq] using hp j
    have eq := hd.2.1
    rw [← same,surplus_rule,surplusMoment_eq_frequency M _ p hp0] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left M.card_pos.ne')).resolve_left hp0.ne')
  · intro hq
    by_contra! hle
    have endpts : ¬(frequency p = 0 ∨ frequency p = 1) := not_or.mpr ⟨hp0.ne',hp1.ne⟩
    have zrate : (limitRates M p).competitive = 0 := by
      simp only [limitRates,ite_eq_right endpts,ite_eq_left hle]
      split <;> first | rfl | split <;> rfl
    linarith

end CQL.Prominence
