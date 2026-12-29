module

public import CQL.Prominence.SparseOptima

/-! G.13, pp. 124–125. The high-sensitivity evaluation need not be continuous.
Apply the source replacement separately at each date of a supremizing sequence. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {J : ℕ}

private theorem finite_rates_le_one (M : Market J) (β : Sensitivity) (x : ℝ) :
    promotedRate M β x ≤ 1 ∧ competitiveRate M β x ≤ 1 := by
  refine ⟨(div_le_one (add_pos (expValue_pos β x) (expValue_pos β _))).2 ?_,
    (div_le_one (fullDenom_pos M β x)).2 ?_⟩
  · linarith [expValue_pos β M.outside]
  · unfold fullDenom; linarith [expValue_pos β M.outside,expValue_pos β M.competitor]

private theorem sales_le_one (τ : Rule J) (A B : ℝ) (hA : A ≤ 1) (hB : B ≤ 1) (i : Fin J) : sales τ A B i ≤ 1 := by
  unfold sales
  calc
    _ ≤ (τ i : ℝ) * 1 + (1-(τ i : ℝ)) * 1 := add_le_add
      (mul_le_mul_of_nonneg_left hA (τ i).2.1) (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr (τ i).2.2))
    _ = _ := by ring

private theorem profit_le_mean (M : Market J) (d : Fin J → ℝ) (h : ∀ i, d i ≤ 1) : profit M d ≤ mean M.margin := by
  apply div_le_div_of_nonneg_right _ M.card_pos.le
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h i) (M.margin_nonneg i)).trans_eq (mul_one _)

/-- A common physical upper bound for the limiting-policy profit on every capped subset. -/
theorem populationProfit_limit_le {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (τ : Rule J) : populationProfit M v share none τ ≤ mean M.margin := by
  have limits := (hv τ).rate_table
  have hA : (limitRates M τ).promoted ≤ 1 := le_of_tendsto limits.2.1 (.of_forall fun b => (finite_rates_le_one M b _).1)
  have hB : (limitRates M τ).competitive ≤ 1 := le_of_tendsto limits.2.2 (.of_forall fun b => (finite_rates_le_one M b _).2)
  have hc := profit_le_mean M _ (sales_le_one τ _ _ hA hB)
  have fine (x c : ℝ) : fineLimitRate x c ≤ 1 := by unfold fineLimitRate; split_ifs <;> norm_num
  have hf := profit_le_mean M (fineSales M τ none) (fun i => sales_le_one τ _ _ (fine _ _) (fine _ _) i)
  exact (add_le_add (mul_le_mul_of_nonneg_left hc share.property.1)
    (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr share.property.2))).trans_eq (by ring)

/-- Pointwise sparse domination of any supplied approximating sequence, at the same supremum. -/
theorem replace_supremizing_sequence {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (cap : Option Fraction) (τ : ℕ → Rule J) (hp : ∀ n, permitted cap (τ n))
    (h : Tendsto (populationProfit M v share none ∘ τ) atTop (𝓝 (policyValue (populationProfit M v share none) cap))) :
    let f := populationProfit M v share none
    ∃ z : ℕ → Rule J, (∀ n, permitted cap (z n) ∧ fractionalCount (z n) ≤ supportBound share cap ∧ f (τ n) ≤ f (z n)) ∧
      Tendsto (f ∘ z) atTop (𝓝 (policyValue f cap)) := by
  let f := populationProfit M v share none
  choose z hz hn hi ht using fun n => sparse_cap_improvement hv share none cap (τ n) (hp n)
  have bound : BddAbove (f '' {p | permitted cap p}) := ⟨mean M.margin,fun _ ⟨p,_,he⟩ => he ▸ populationProfit_limit_le hv share p⟩
  refine ⟨z,fun n => ⟨hz n,hn n,hi n⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds hi (fun n => le_csSup bound ⟨z n,hz n,rfl⟩)

/-- A sparse sequence approaching the actual capped policy supremum always exists. -/
theorem exists_sparse_supremizing_sequence {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : Fraction) (cap : Option Fraction) :
    let f := populationProfit M v share none
    ∃ z : ℕ → Rule J, (∀ n, permitted cap (z n) ∧ fractionalCount (z n) ≤ supportBound share cap) ∧
      Tendsto (f ∘ z) atTop (𝓝 (policyValue f cap)) := by
  let f := populationProfit M v share none
  let K := {p : Rule J | permitted cap p}
  have hK : K.Nonempty := by
    let p : Rule J := fun _ => ⟨0,by norm_num,by norm_num⟩
    refine ⟨p,?_⟩
    cases cap with
    | none => trivial
    | some ρ => simpa [K,permitted,frequency,mean,p] using ρ.property.1
  have bound : BddAbove (f '' K) := ⟨mean M.margin,fun _ ⟨p,_,he⟩ => he ▸ populationProfit_limit_le hv share p⟩
  obtain ⟨u,_,hu,hin⟩ := exists_seq_tendsto_sSup (hK.image f) bound
  choose τ hτ he using hin
  have h : Tendsto (f ∘ τ) atTop (𝓝 (policyValue f cap)) := hu.congr fun n => (he n).symm
  obtain ⟨z,hz,hl⟩ := replace_supremizing_sequence hv share cap τ hτ h
  exact ⟨z,fun n => ⟨(hz n).1,(hz n).2.1⟩,hl⟩

end CQL.Prominence
