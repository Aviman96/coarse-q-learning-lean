module

public import CQL.Equilibrium.BalancedCancellation
public import CQL.Dynamics.BalancedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique equilibrium on a balanced tree

December 24, Proposition I.1, physical pp. 148–149, lines 9427–9429
and 9464–9466. At a fixed point the cancellation is a sum of nonnegative
terms, detecting every nonzero centered coordinate at positive sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Real
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {c : ℝ}

/-- The unique SVE in the original valuation coordinates. -/
theorem isSVE_iff (h : Balanced T c) (β : Sensitivity) (v : Valuation S) :
    IsSVE T β v ↔ v = fun _ => c := by
  refine ⟨fun hv => ?_,fun he => he.symm ▸ h.isSVE β⟩
  by_cases hb : β = 0
  · subst β
    exact hv.trans (h.zero_assessment v)
  have hβ : (β : ℝ) ≠ 0 := by exact_mod_cast hb
  let u := fun s => (β : ℝ) * (v s - c)
  have hz : ∑ s, propensity T β v s * (u s * sinh (u s)) = 0 := by
    refine Eq.trans ?_ ((congrArg (fun r => (β : ℝ)*r) (h.cancellation β v)).trans (mul_zero _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have he : assessment T β v s = v s := congrFun hv.symm s
    rw [← assessment_mul_propensity,he]
    dsimp only [u]
    ring
  have hn (s : S) : (u s)^2 / 2 ≤ u s * sinh (u s) :=
    (cosh_lower _).trans (cosh_dissipation _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (propensity_pos T β v s).le ((show 0 ≤ (u s)^2 / 2 by positivity).trans
      (hn s))).mp hz
  funext s
  have hs := (mul_eq_zero.mp (hterm s (Finset.mem_univ _))).resolve_left
    (propensity_pos T β v s).ne'
  have hu : u s = 0 := by nlinarith [hn s]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hβ)

/-- In the centered coordinates of Appendix I the same statement is
uniqueness of the zero vector. -/
theorem centered_isSVE_iff (h : Balanced T c) (β : Sensitivity) (v : Valuation S) :
    IsSVE T β (fun s => v s + c) ↔ v = 0 := by
  rw [h.isSVE_iff]
  constructor
  · intro he
    funext s
    exact add_right_cancel (show v s + c = 0 + c by rw [zero_add]; exact congrFun he s)
  · rintro rfl
    simp

/-- The equilibrium frequencies are uniquely determined even when the
support is disconnected or every centered payoff vanishes. -/
theorem equilibrium (h : Balanced T c) (β : Sensitivity) :
    let p : Valuation S := fun _ => c
    let x := fun s => availability T s / 2
    (∀ v, IsSVE T β v ↔ v = p) ∧ propensity T β p = x ∧ (p,x) ∈ jointStateDomain S ∧
      ∀ z ∈ jointStateDomain S, jointDrift T β z = 0 ↔ z = (p,x) := by
  have he := h.propensity_eq β c
  refine ⟨h.isSVE_iff β,he,⟨Set.mem_univ _,he ▸ propensity_mem_positiveSimplex T β _⟩,?_⟩
  rintro ⟨v,x⟩ hx
  rw [jointDrift_eq_zero_iff T β v ⟨x,hx.2⟩, h.isSVE_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact Prod.ext rfl he
  · rintro e
    have hv : v = fun _ => c := congrArg Prod.fst e
    exact ⟨hv,(show x = fun s => availability T s / 2 from congrArg Prod.snd e).trans
      (by rw [hv,he])⟩

end CQL.Balanced
