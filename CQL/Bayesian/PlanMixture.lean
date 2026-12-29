module

public import CQL.Bayesian.FiniteLaws
import Mathlib.Tactic.Linarith

/-!
# Feasible plans and menu marginals

The product construction proves nonvacuity. All later comparisons
apply to arbitrary correlations across the counterfactual rows of a
single plan.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def Marginals (α : Law (Selector H)) (σ : ChoiceProfile H) : Prop :=
  ∀ ω s, ∑ φ, α.mass φ * (pureProfile φ).val ω s = σ.val ω s

def rowLaw (σ : ChoiceProfile H) (ω : Menu H) : Law {s : S // s ∈ ω.val} where
  mass s := σ.val ω s.val
  nonneg s := σ.nonneg ω s.val
  total := by simpa [Finset.sum_attach] using σ.sum_row ω

def independent (σ : ChoiceProfile H) : Law (Selector H) := Law.product (rowLaw σ)

theorem independent_apply (σ : ChoiceProfile H) (φ : Selector H) :
    (independent σ).mass φ = ∏ ω, σ.val ω (φ ω).val := rfl

theorem independent_marginals (σ : ChoiceProfile H) : Marginals (independent σ) σ := by
  intro ω s
  rw [show (∑ φ, (independent σ).mass φ * (pureProfile φ).val ω s) =
      ∑ j : {i : S // i ∈ ω.val}, σ.val ω j.val * (if s = j.val then 1 else 0)
    from Law.product_eval (rowLaw σ) ω (fun j => if s = j.val then 1 else 0)]
  by_cases hs : s ∈ ω.val
  · rw [Finset.sum_eq_single (⟨s,hs⟩ : {i : S // i ∈ ω.val})]
    · simp
    · intro j _ hne
      have e : s ≠ j.val := fun h => hne (Subtype.ext h.symm)
      simp [e]
    · simp
  · rw [σ.of_notMem ω hs]
    exact Finset.sum_eq_zero fun j _ => by
      have he : s ≠ j.val := fun h => hs (h.symm ▸ j.property)
      simp [he]

theorem pure_marginals (φ : Selector H) :
    (independent (pureProfile φ)).mass φ = 1 ∧
      Marginals (independent (pureProfile φ)) (pureProfile φ) :=
  ⟨by simp [independent_apply], independent_marginals _⟩

namespace Marginals
variable {α : Law (Selector H)} {σ : ChoiceProfile H} (h : Marginals α σ)
include h

theorem positive (ω : Menu H) (s : S) :
    0 < σ.val ω s ↔ ∃ φ, 0 < α.mass φ ∧ (φ ω).val = s := by
  rw [← h ω s, α.sum_pos (fun φ => (pureProfile φ).val ω s)
    (fun φ => (pureProfile φ).nonneg ω s)]
  have hi (a : S) : (0 : ℝ) < (if s = a then 1 else 0) ↔ a = s := by
    by_cases h : s = a <;> simp [h,eq_comm]
  simp only [pureProfile_apply, hi]

theorem eval (ω : Menu H) (f : S → ℝ) :
    ∑ φ, α.mass φ * f (φ ω).val = ∑ s, σ.val ω s * f s := by
  simp_rw [← h ω, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := S))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp [ite_mul, mul_ite]

theorem greedy_iff (v : Valuation S) :
    Greedy H v σ ↔ ∀ φ, 0 < α.mass φ → ∀ ω, Maximizes H v ω (φ ω).val := by
  constructor
  · exact fun g φ hp ω => g ω _ ((h.positive _ _).mpr ⟨φ,hp,rfl⟩)
  · intro g ω s hs
    obtain ⟨φ,hp,rfl⟩ := (h.positive _ _).mp hs
    exact g φ hp ω

end Marginals
end CQL.Bayesian
