module

public import CQL.Prominence.RandomMixedExamples

/-! December G.8, (G.25)–(G.26). Compare the eight deterministic
policies under one rule for both consumer types, then minimize frequency
among the primary maximizers. -/
@[expose] public section
noncomputable section
namespace CQL.Prominence

theorem TwoSetup.all_fine {M : Market 2} (h : TwoSetup M) (Q : Finset (Fin 2)) :
    LeastProminenceOptimum (mixedDet M 0) Q ↔ Q = ∅ :=
  fine_deterministic_selected M _ h.fine_policy Q

namespace ThreeSetup
variable {M : Market 3}

theorem all_fine (h : ThreeSetup M) (Q : Finset (Fin 3)) :
    LeastProminenceOptimum (mixedDet M 0) Q ↔ Q = {1} :=
  fine_deterministic_selected M _ h.fine_policy Q

theorem candidate_gap (h : ThreeSetup M) (s : Fraction) :
    mixedDet M s {0} - mixedDet M s {0,1} =
      ((s:ℝ)*threeRate M*(M.margin 1 + M.margin 2) - M.margin 1)/3 := by
  rw [(h.mixed_candidates s).1,(h.mixed_candidates s).2]
  ring

/-- A larger fine share strictly shifts the profit comparison toward the pair.
At zero coarse share the minimum-frequency policy itself is medium-only. -/
theorem composition (h : ThreeSetup M) (s t : Fraction) (lt : (s:ℝ) < t) :
    mixedDet M s {0} - mixedDet M s {0,1} < mixedDet M t {0} - mixedDet M t {0,1} := by
  rw [h.candidate_gap,h.candidate_gap]
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt (three_outcome h).rate_mem.1)
    (add_pos (h.margin_pos 1) (h.margin_pos 2))]

theorem other_lt_pair (h : ThreeSetup M) (s : Fraction) (hs : 0 < (s:ℝ))
    (Q : Finset (Fin 3)) (nh : Q ≠ {0}) (np : Q ≠ {0,1}) :
    mixedDet M s Q < mixedDet M s {0,1} := by
  have hc : deterministicProfit M Q < deterministicProfit M {0,1} := by
    have cases : ∀ P : Finset (Fin 3), P ≠ {0} → P ≠ {0,1} → (P = ∅ ∨ 2 ∈ P) ∨ P = {1} := by decide
    rw [(three_outcome h).profit_pair]
    rcases cases Q nh np with hzero|rfl
    · rw [(three_outcome h).other_profit Q hzero]
      linarith [h.margin_pos 0,h.margin_pos 1]
    rw [(three_outcome h).profit_medium]
    linarith [h.margin_pos 0]
  have opt : fineProfit M (deterministicRule {0,1}) = fineValue M := by
    rw [h.fine_profit,h.fine_value]
    simp
  rw [mixedDet_eq,mixedDet_eq,opt]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc hs)
    (mul_le_mul_of_nonneg_left (fineProfit_le M _) (sub_nonneg.mpr s.2.2))

theorem mixed_primary (h : ThreeSetup M) (s : Fraction) (hs : 0 < (s:ℝ))
    (Q : Finset (Fin 3)) :
    PrimaryOptimum (mixedDet M s) Q ↔
      (Q = {0} ∧ M.margin 1 ≤ (s:ℝ)*threeRate M*(M.margin 1 + M.margin 2)) ∨
      (Q = {0,1} ∧ (s:ℝ)*threeRate M*(M.margin 1 + M.margin 2) ≤ M.margin 1) := by
  have gap := h.candidate_gap s
  constructor
  · intro hQ
    by_cases h0 : Q = {0}
    · subst Q
      exact .inl ⟨rfl,by linarith only [gap,hQ {0,1}]⟩
    by_cases h01 : Q = {0,1}
    · subst Q
      exact .inr ⟨rfl,by linarith only [gap,hQ {0}]⟩
    exact ((h.other_lt_pair s hs Q h0 h01).not_ge (hQ _)).elim
  rintro (⟨rfl,sel⟩|⟨rfl,sel⟩) P
  · have le : mixedDet M s {0,1} ≤ mixedDet M s {0} := by linarith only [gap,sel]
    by_cases h0 : P = {0}
    · rw [h0]
    by_cases h01 : P = {0,1}
    · exact h01 ▸ le
    exact (h.other_lt_pair s hs P h0 h01).le.trans le
  by_cases h0 : P = {0}
  · rw [h0]
    linarith only [gap,sel]
  by_cases h01 : P = {0,1}
  · rw [h01]
  exact (h.other_lt_pair s hs P h0 h01).le

theorem mixed_selected (h : ThreeSetup M) (s : Fraction) (hs : 0 < (s:ℝ))
    (Q : Finset (Fin 3)) :
    LeastProminenceOptimum (mixedDet M s) Q ↔
    Q = if M.margin 1 ≤ (s:ℝ)*threeRate M*(M.margin 1 + M.margin 2) then {0} else {0,1} := by
  by_cases sel : M.margin 1 ≤ (s:ℝ)*threeRate M*(M.margin 1 + M.margin 2)
  · rw [ite_eq_left sel]
    have opt := (h.mixed_primary s hs {0}).2 (.inl ⟨rfl,sel⟩)
    constructor
    · rintro ⟨hQ,freq⟩
      rcases (h.mixed_primary s hs Q).1 hQ with ⟨eq,_⟩|⟨rfl,_⟩
      · exact eq
      have hf := freq _ opt
      norm_num at hf
    rintro rfl
    refine ⟨opt,fun P hp => ?_⟩
    rcases (h.mixed_primary s hs P).1 hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  rw [ite_eq_right sel]
  have unique (P) : PrimaryOptimum (mixedDet M s) P ↔ P = {0,1} := by
    rw [h.mixed_primary s hs P]
    simp [sel,(lt_of_not_ge sel).le]
  constructor
  · exact fun hq => (unique _).1 hq.1
  rintro rfl
  refine ⟨(unique _).2 rfl,fun P hp => ?_⟩
  rw [(unique P).1 hp]

end ThreeSetup
end CQL.Prominence
