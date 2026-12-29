module

public import CQL.Embedding.Support

/-!
# Selection, conditional rewards and equilibria of the enlarged table

December 24, lines 5536–5553. The left rows contribute mass h times
their original expectations. Each right row is a forced choice.
-/

@[expose] public section
noncomputable section

namespace CQL.Embedding
open Cycling

variable {k : ℕ} (p : Table k) (β : Sensitivity) (v : Valuation (Labels k))

def left (v : Valuation (Labels k)) : Valuation Classes := v ∘ Sum.inl

def liftValues (w : Valuation Classes) : Valuation (Labels k) := Sum.elim w (prize p)

@[simp] theorem left_liftValues (w : Valuation Classes) : left (liftValues p w) = w := rfl

theorem logit_left (ω : Menu support) (s : Classes) :
    logit β v (leftRow k ω).val (.inl s) = logit β (left v) ω.val s := by
  simp only [leftRow_val, logit, mem_original, logitDenom, Finset.sum_map, original_apply]
  rfl

theorem payoff_left (ω : Menu support) (s : Classes) :
    payoff0 (enlarged p) (leftRow k ω).val (.inl s) = payoff0 (core p).tree ω.val s := by
  by_cases hs : s ∈ ω.val
  · rw [payoff0_of_mem (enlarged p) (leftRow k ω).property ((mem_original _ _).mpr hs),
      payoff0_of_mem (core p).tree ω.property hs]
    rfl
  · rw [leftRow_val, payoff0_of_notMem _ _ (mt (mem_original s ω.val).mp hs), payoff0_of_notMem _ _ hs]

theorem payoff_solo (j : Fin k) :
    payoff0 (enlarged p) (solo j).val (.inr j) = prize p j := by
  rw [payoff0_of_mem (enlarged p) (solo j).property (Finset.mem_singleton_self _)]
  rfl

theorem propensity_left (s : Classes) :
    propensity (enlarged p) β v (.inl s) = mass p * propensity (core p).tree β (left v) s := by
  rw [propensity, propensity, selectionMass_eq_sum_univ, selectionMass_eq_sum_univ]
  change ∑ m : Menu (fixed k), p.mass m * logit β v m.val (.inl s) =
    mass p * ∑ ω : Menu support, (core p).1.val ω * logit β (left v) ω.val s
  rw [split_sum, Finset.mul_sum]
  have h : ∑ j : Fin k, p.mass (solo j) * logit β v (solo j).val (.inl s) = 0 := by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun ω _ => by rw [mass_leftRow, logit_left, mul_assoc]

theorem reward_left (s : Classes) :
    rewardMass (enlarged p) β v (.inl s) = mass p * rewardMass (core p).tree β (left v) s := by
  rw [rewardMass, rewardMass, profileRewardMass_eq_sum_univ, profileRewardMass_eq_sum_univ]
  change ∑ m : Menu (fixed k), p.mass m * logit β v m.val (.inl s) *
    payoff0 (enlarged p) m.val (.inl s) =
    mass p * ∑ ω : Menu support, (core p).1.val ω * logit β (left v) ω.val s *
      payoff0 (core p).tree ω.val s
  rw [split_sum, Finset.mul_sum]
  have h : ∑ j : Fin k, p.mass (solo j) * logit β v (solo j).val (.inl s) *
      payoff0 (enlarged p) (solo j).val (.inl s) = 0 := by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun ω _ => by
    rw [mass_leftRow, logit_left, payoff_left]
    simp only [mul_assoc]

theorem propensity_solo (j : Fin k) :
    propensity (enlarged p) β v (.inr j) = weight p j := by
  rw [propensity, selectionMass_eq_sum_univ]
  change ∑ m : Menu (fixed k), p.mass m * logit β v m.val (.inr j) = _
  rw [split_sum]
  simp [weight]

theorem reward_solo (j : Fin k) :
    rewardMass (enlarged p) β v (.inr j) = weight p j * prize p j := by
  rw [rewardMass, profileRewardMass_eq_sum_univ]
  change ∑ m : Menu (fixed k), p.mass m * logit β v m.val (.inr j) *
    payoff0 (enlarged p) m.val (.inr j) = _
  rw [split_sum]
  have h : ∑ ω, p.mass (leftRow k ω) * logit β v (leftRow k ω).val (.inr j) *
      payoff0 (enlarged p) (leftRow k ω).val (.inr j) = 0 := by simp
  rw [h, zero_add, Finset.sum_eq_single j]
  · rw [payoff_solo, solo_val, logit_singleton, ite_eq_left rfl, mul_one]
    rfl
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem assessment_split :
    assessment (enlarged p) β v = liftValues p (assessment (core p).tree β (left v)) := by
  funext i
  cases i with
  | inl s =>
    rw [assessment, reward_left, propensity_left, mul_div_mul_left _ _ (mass_pos p).ne']
    rfl
  | inr j =>
    rw [assessment, reward_solo, propensity_solo, mul_div_cancel_left₀ _ (weight_pos p j).ne']
    rfl

theorem normalized_left :
    left (normalizedDrift (enlarged p) β v) = normalizedDrift (core p).tree β (left v) := by
  rw [normalizedDrift, assessment_split]
  rfl

theorem normalized_solo (j : Fin k) :
    normalizedDrift (enlarged p) β v (.inr j) = prize p j - v (.inr j) := by
  rw [normalizedDrift, assessment_split]
  rfl

theorem sve_iff :
    IsSVE (enlarged p) β v ↔ IsSVE (core p).tree β (left v) ∧ v = liftValues p (left v) := by
  rw [IsSVE, assessment_split]
  constructor
  · intro hv
    have hc : left v = assessment (core p).tree β (left v) := congrArg left hv
    exact ⟨hc, by rwa [hc]⟩
  · rintro ⟨hc,hv⟩
    exact hv.trans (congrArg (liftValues p) hc)

theorem unique_sve (hu : ∃! w, IsSVE (core p).tree β w) :
    ∃! v, IsSVE (enlarged p) β v := by
  obtain ⟨w, hw, hw'⟩ := hu
  refine ⟨liftValues p w, (sve_iff p β _).mpr ⟨hw, rfl⟩, ?_⟩
  intro u hu
  obtain ⟨hc, he⟩ := (sve_iff p β u).mp hu
  exact he.trans (congrArg (liftValues p) (hw' _ hc))

end CQL.Embedding
