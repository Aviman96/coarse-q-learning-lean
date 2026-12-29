module

public import CQL.Equilibrium.BalancedBinary
public import CQL.Equilibrium.ClassShift
public import CQL.Core.Recursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering at the common midpoint

December 24, Appendix I, physical p. 148, lines 9412–9423. Centering is
a common translation of supported incidence means and valuations. Neither
the available pairs nor any visit counts change.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open BinaryConstantSum Regularity

/-- Subtracting the same amount from the prior valuation and every
realized reward commutes with the exact visit-count recursion, pathwise. -/
theorem centered_visits {S : Type*} [DecidableEq S] (κ : Prior S) (v₀ : Valuation S)
    (choice : ℕ → S) (reward : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    learningValuation κ (v₀ - fun _ => c) choice (fun k => reward k - c) n =
      learningValuation κ v₀ choice reward n - fun _ => c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [learningValuation,learningValuation,ih]
    funext s
    simp only [Pi.sub_apply]
    ring

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) (c : ℝ)

/-- The existing CQL incidence translation, with unchanged support and masses. -/
abbrev centered : ReducedTree S := translate T (fun _ => -c)

theorem centered_B (s r : S) : B (centered T c) 0 s r = B T c s r := by
  unfold B
  rw [sub_zero]
  change mass0 T {s,r} * payoff0 (centered T c) {s,r} s = _
  by_cases hm : {s,r} ∈ T.support.menus
  · have he := translate_payoff T (fun _ => -c) ⟨{s,r},hm⟩ (i := s) (by simp)
    rw [show payoff0 (centered T c) {s,r} s = payoff0 T {s,r} s + -c from he, sub_eq_add_neg]
  · simp [hm]

theorem centered_iff : Balanced (centered T c) 0 ↔ Balanced T c := by
  have he (s r : S) (hm : {s,r} ∈ T.support.menus) :
      payoff0 (centered T c) {s,r} s + payoff0 (centered T c) {s,r} r = 2*0 ↔
        payoff0 T {s,r} s + payoff0 T {s,r} r = 2*c := by
    have hs : payoff0 (centered T c) {s,r} s = payoff0 T {s,r} s + -c :=
      translate_payoff T (fun _ => -c) ⟨{s,r},hm⟩ (i := s) (by simp)
    have hr : payoff0 (centered T c) {s,r} r = payoff0 T {s,r} r + -c :=
      translate_payoff T (fun _ => -c) ⟨{s,r},hm⟩ (i := r) (by simp)
    rw [hs,hr]
    constructor <;> intro H <;> linarith
  constructor
  · intro h
    exact ⟨⟨h.binary,fun s r hm => (he s r hm).mp (h.total s r hm)⟩,
      fun s => by simpa only [centered_B] using h.row s⟩
  · intro h
    exact ⟨⟨h.binary,fun s r hm => (he s r hm).mpr (h.total s r hm)⟩,
      fun s => by simpa only [centered_B] using h.row s⟩

/-- Pair probabilities and centered payoffs are zero off support, with
symmetric masses and skew payoffs even on the diagonal. -/
theorem setup (h : BinaryConstantSum T c) :
    (∀ s r, mass0 T {s,r} = mass0 T {r,s}) ∧
    (∀ s r, payoff0 (centered T c) {s,r} s = -payoff0 (centered T c) {r,s} r) ∧
    (∀ s, ∑ r, mass0 T {s,r} = availability T s) ∧
    (fun s => availability T s / 2) ∈ positiveSimplex S := by
  refine ⟨fun s r => by rw [Finset.pair_comm],?_,h.sum_pairMass,?_⟩
  · intro s r
    rw [Finset.pair_comm r s]
    by_cases hm : {s,r} ∈ T.support.menus
    · have hs : payoff0 (centered T c) {s,r} s = payoff0 T {s,r} s + -c :=
        translate_payoff T (fun _ => -c) ⟨{s,r},hm⟩ (i := s) (by simp)
      have hr : payoff0 (centered T c) {s,r} r = payoff0 T {s,r} r + -c :=
        translate_payoff T (fun _ => -c) ⟨{s,r},hm⟩ (i := r) (by simp)
      linarith [h.total s r hm]
    · rw [payoff0_of_unsupported (centered T c) hm,payoff0_of_unsupported (centered T c) hm,neg_zero]
  · rw [← h.propensity_eq 0 c]
    exact propensity_mem_positiveSimplex _ _ _

variable (β : Sensitivity)

theorem centered_normalized_drift (v : Valuation S) :
    normalizedDrift (centered T c) β (v + fun _ => -c) = normalizedDrift T β v := by
  rw [normalizedDrift,centered,translate_assessment]
  change assessment T β (fun s => v s + -c) + (fun _ => -c) - (v + fun _ => -c) = _
  rw [assessment_add_const,add_sub_add_right_eq_sub]
  rfl

theorem centered_joint_drift (z : Valuation S × Valuation S) :
    jointDrift (centered T c) β (z + ((fun _ => -c),0)) = jointDrift T β z := by
  have he : propensity (centered T c) β (z.1 + fun _ => -c) = propensity T β z.1 :=
    propensity_add_const T β z.1 (-c)
  simp only [jointDrift,Prod.fst_add,Prod.snd_add,add_zero,he,centered_normalized_drift]

theorem centered_normalized (v : ℝ → Valuation S) (I : Set ℝ) :
    IsNormalizedTrajectoryOn (centered T c) β (fun t => v t + fun _ => -c) I ↔
      IsNormalizedTrajectoryOn T β v I := by
  constructor
  · intro h t ht
    simpa only [add_sub_cancel_right,centered_normalized_drift] using
      (h t ht).sub_const (fun _ => -c)
  · intro h t ht
    simpa only [centered_normalized_drift] using (h t ht).add_const (fun _ => -c)

theorem centered_joint (z : ℝ → Valuation S × Valuation S) (I : Set ℝ) :
    IsJointTrajectoryOn (centered T c) β (fun t => z t + ((fun _ => -c),0)) I ↔
      IsJointTrajectoryOn T β z I := by
  constructor
  · intro h
    refine ⟨fun t ht => ⟨Set.mem_univ _,?_⟩,fun t ht => ?_⟩
    · simpa only [Prod.snd_add,add_zero] using (h.1 ht).2
    · simpa only [add_sub_cancel_right,centered_joint_drift] using
        (h.2 t ht).sub_const ((fun _ => -c),0)
  · intro h
    refine ⟨fun t ht => ⟨Set.mem_univ _,?_⟩,fun t ht => ?_⟩
    · simpa only [Prod.snd_add,add_zero] using (h.1 ht).2
    · simpa only [centered_joint_drift] using (h.2 t ht).add_const ((fun _ => -c),0)

end CQL.Balanced
