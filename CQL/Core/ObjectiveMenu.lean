module

public import CQL.Core.ReducedTree
public import Mathlib.Algebra.BigOperators.Field

/-!
# Objective menus and within-class implementation

Main text, lines 121–154 and 208–220 (PDF pp. 5–8). Appendix A,
Lemma A.1, lines 125–141 (PDF p. 48).
-/

@[expose] public section

noncomputable section

namespace CQL

/-- All nonempty physical menus, including menus of probability zero. -/
abbrev PhysicalMenu (A : Type*) [DecidableEq A] := {ψ : Finset A // ψ.Nonempty}

variable {A S : Type*} [DecidableEq A] [DecidableEq S]

/-- Alternatives in a physical menu that implement a specified class. -/
def representatives (ρ : A → S) (ψ : PhysicalMenu A) (s : S) : Finset A :=
  ψ.val.filter fun a => ρ a = s

theorem representatives_nonempty_iff (ρ : A → S) (ψ : PhysicalMenu A) (s : S) :
    (representatives ρ ψ s).Nonempty ↔ s ∈ ψ.val.image ρ := by
  simp [representatives, Finset.Nonempty, Finset.mem_image]

/-- A fixed exogenous row on the representatives of each available class.
The total weights extend by zero outside each row. -/
structure WithinClassKernel (ρ : A → S) where
  weight : PhysicalMenu A → S → A → ℝ
  nonneg : ∀ ψ s a, 0 ≤ weight ψ s a
  zero_of_notMem : ∀ ψ s a, a ∉ representatives ρ ψ s → weight ψ s a = 0
  sum_one : ∀ ψ s, s ∈ ψ.val.image ρ → ∑ a ∈ representatives ρ ψ s, weight ψ s a = 1

/-- Expected reward given the physical menu and an available chosen class. -/
def physicalMean {ρ : A → S} (K : WithinClassKernel ρ) (μ : A → ℝ)
    (ψ : PhysicalMenu A) (s : S) : ℝ :=
  ∑ a ∈ representatives ρ ψ s, K.weight ψ s a * μ a

/-- The probability and mean primitives for the finite reduction. -/
structure ObjectiveModel (A S : Type*) [Fintype A] [DecidableEq A] [DecidableEq S] where
  classOf : A → S
  mass : PhysicalMenu A → ℝ
  mass_nonneg : ∀ ψ, 0 ≤ mass ψ
  sum_mass : ∑ ψ, mass ψ = 1
  implementation : WithinClassKernel classOf
  mean : A → ℝ

/-- Equal probabilities for every representative of the chosen class. -/
def uniformKernel (ρ : A → S) : WithinClassKernel ρ where
  weight ψ s a := if a ∈ representatives ρ ψ s then 1 / ((representatives ρ ψ s).card : ℝ) else 0
  nonneg ψ s a := by
    split_ifs
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  zero_of_notMem ψ s a h := ite_eq_right h
  sum_one ψ s hs := by
    let r := representatives ρ ψ s
    have hr : (r.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr ((representatives_nonempty_iff ρ ψ s).2 hs))
    change (∑ a ∈ r, if a ∈ r then 1 / (r.card : ℝ) else 0) = 1
    simp [hr]

@[simp] theorem uniformKernel_weight (ρ : A → S) (ψ : PhysicalMenu A) (s : S) (a : A) :
    (uniformKernel ρ).weight ψ s a =
      if a ∈ representatives ρ ψ s then 1 / ((representatives ρ ψ s).card : ℝ) else 0 := rfl

/-- Main-text equation for the within-class arithmetic mean, including signed rewards. -/
theorem physicalMean_uniform (ρ : A → S) (μ : A → ℝ) (ψ : PhysicalMenu A) (s : S) :
    physicalMean (uniformKernel ρ) μ ψ s =
      (∑ a ∈ representatives ρ ψ s, μ a) / ((representatives ρ ψ s).card : ℝ) := by
  rw [physicalMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [ha, div_eq_mul_inv, mul_comm]

end CQL
