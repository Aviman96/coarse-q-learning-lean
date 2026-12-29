module

public import CQL.Equilibrium.HighSensitivity

/-! # The entire fixed-score limit of logit, including ties -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {S : Type*} [DecidableEq S]

def leaders (v : Valuation S) (ω : Finset S) : Finset S :=
  ω.filter fun s => ∀ r ∈ ω, v r ≤ v s

theorem finite_choice (β : Sensitivity) (v : Valuation S) {ω : Finset S}
    (hω : ω.Nonempty) (s : S) :
    (∑ r ∈ ω, logit β v ω r) = 1 ∧ (0 < logit β v ω s ↔ s ∈ ω) ∧
    (s ∉ ω → logit β v ω s = 0) ∧ logit 0 v ω s =
      if s ∈ ω then 1 / (ω.card:ℝ) else 0 :=
  ⟨sum_logit _ _ hω,logit_pos_iff ..,fun h => logit_of_notMem _ _ h,logit_zero ..⟩

theorem below {v : Valuation S} {ω : Finset S} {s : S} (h : s ∉ leaders v ω) :
    Tendsto (fun β : Sensitivity => logit β v ω s) atTop (𝓝 0) := by
  by_cases hs : s ∈ ω
  · have hn : ¬∀ r ∈ ω, v r ≤ v s := fun ha => h (Finset.mem_filter.mpr ⟨hs,ha⟩)
    push Not at hn
    obtain ⟨r,hr,hlt⟩ := hn
    have hm : Tendsto (fun β : Sensitivity => (β:ℝ) * (v s - v r)) atTop atBot :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_neg (sub_neg.2 hlt) tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp hm) (fun b => logit_nonneg b v ω s)
      (fun b => logit_le_exp_gap b v s hr)
  simp [logit_of_notMem _ _ hs]

theorem concentration (v : Valuation S) {ω : Finset S} (hw : ω.Nonempty) (s : S) :
    Tendsto (fun β : Sensitivity => logit β v ω s) atTop
      (𝓝 (if s ∈ leaders v ω then 1 / ((leaders v ω).card:ℝ) else 0)) := by
  split_ifs with hs
  · let M := leaders v ω
    have hsub : M ⊆ ω := Finset.filter_subset _ _
    have hpos : (M.card:ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨s,hs⟩)
    have hrest : Tendsto (fun b : Sensitivity => ∑ i ∈ ω \ M, logit b v ω i)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (ω \ M) (fun i hi =>
        below (v := v) (ω := ω) (s := i) (Finset.mem_sdiff.mp hi).2)
    have ha (b : Sensitivity) :
        logit b v ω s = (1 - ∑ i ∈ ω \ M, logit b v ω i) / M.card := by
      apply (eq_div_iff hpos).mpr
      rw [eq_sub_iff_add_eq,← sum_logit b v hw,← Finset.sum_sdiff hsub]
      have he : ∑ i ∈ M, logit b v ω i = M.card * logit b v ω s := by
        rw [Finset.sum_congr rfl (g := fun _ => logit b v ω s) (fun i hi => ?_),
          Finset.sum_const,nsmul_eq_mul]
        have hv : v i = v s :=
          le_antisymm ((Finset.mem_filter.mp hs).2 _ (hsub hi))
            ((Finset.mem_filter.mp hi).2 _ (hsub hs))
        rw [logit_of_mem _ _ (hsub hi),logit_of_mem _ _ (hsub hs),hv]
      rw [he,mul_comm,add_comm]
    simp_rw [ha]
    simpa [M] using ((tendsto_const_nhds (x := (1:ℝ))).sub hrest).div_const (M.card:ℝ)
  · exact below hs

end CQL.StandingModel
