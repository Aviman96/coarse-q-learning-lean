module

public import CQL.Embedding.Cells
public import CQL.Embedding.Reduction
public import CQL.Probability.HarmonicInterpolation

/-!
# Exact restrictions of the harmonic recursion

The count is the number of original observations strictly before the
current date. Even at time zero the projected empirical frequency has
exactly the restricted prior in its numerator and denominator.
-/

@[expose] public section
noncomputable section

namespace CQL.Embedding
open Cycling Probability

variable {Ω A S : Type*} [Fintype S] [DecidableEq S]

def observedPair [DecidableEq A] (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S) (x : Ω) (t : ℕ) :
    Pair S :=
  (pathValue X κ v₀ t x, learningFrequency κ (fun j => X.choice j x) t)

theorem observedPair_relabel (T : ReducedTree S) (X : Draws Ω (Objective.Arms T) S)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) :
    observedPair X κ v₀ x = TableRelabel.state (Objective.canonicalLabels T) ∘
      jointObservationState (Objective.canonical T) X κ v₀ x := by
  have he : priorMass (retainedPrior (Objective.canonical T) κ) = priorMass κ :=
    Equiv.sum_comp (Objective.canonicalLabels T) κ.val
  funext t
  refine Prod.ext rfl (funext fun s => ?_)
  change _ = (κ.val s + (visitsBefore (fun j => X.choice j x) t s : ℝ)) /
    (priorMass (retainedPrior (Objective.canonical T) κ) + t)
  rw [he]
  rfl

variable {k : ℕ} {p : Table k} {X : PhysicalDraws Ω k} {x : Ω}
  (κ : Prior (Labels k)) (v₀ : Valuation (Labels k))

theorem core_recursion (hx : Objective.Explained (enlarged p) X x) (t : ℕ) (s : Classes) :
    (visitsBefore (fun j => X.choice j x) t (.inl s) : ℝ) =
      visitsBefore (fun j => (coreDraws p X).choice j x) (coreCount X t x) s ∧
    pathValue X κ v₀ t x (.inl s) =
      pathValue (coreDraws p X) (corePrior κ) (left v₀) (coreCount X t x) x s := by
  induction t with
  | zero => exact ⟨by change _ = (visitsBefore _ 0 s : ℝ); simp, rfl⟩
  | succ t ih =>
    unfold pathValue at *
    rcases cell_cases (X.arm t x) with ⟨i,hi⟩ | ⟨j,hj⟩
    · have hch : X.choice t x = .inl ((coreDraws p X).choice (coreCount X t x) x) := by
        change X.choice t x = .inl ((coreCells X (coreCount X t x) x).2.val)
        rw [coreCells_eq hi, (hx t).2.1, hi]
        rfl
      have hr : reward X t x = reward (coreDraws p X) (coreCount X t x) x := by
        exact (hx t).2.2.trans (congrArg p.payoff
          (hi.trans (congrArg (leftCell k) (coreCells_eq hi).symm)))
      rw [coreCount_succ, hi, mark_left, ite_eq_left (show (some i).isSome = true from rfl)]
      simp only [visitsBefore_succ, learningValuation_succ, visitIndicator, gain,
        ih.1, ih.2, hch, hr, Sum.inl.injEq]
      exact ⟨trivial,rfl⟩
    · have hch : X.choice t x = .inr j := by rw [(hx t).2.1, hj]; rfl
      rw [coreCount_succ, hj, mark_solo, ite_eq_right (by decide), Nat.add_zero]
      simp only [visitsBefore_succ, learningValuation_succ, visitIndicator, hch,
        Sum.inr_ne_inl, ↓reduceIte, zero_mul, add_zero, ih.1, ih.2, and_self]

theorem core_path (hx : Objective.Explained (enlarged p) X x) (t : ℕ) :
    left (pathValue X κ v₀ t x) =
      pathValue (coreDraws p X) (corePrior κ) (left v₀) (coreCount X t x) x :=
  funext fun s => (core_recursion κ v₀ hx t s).2

theorem core_total (hx : Objective.Explained (enlarged p) X x) (t : ℕ) :
    total (observedPair X κ v₀ x t).2 =
      (priorMass (corePrior κ) + coreCount X t x) / (priorMass κ + t) := by
  simp only [total, observedPair, learningFrequency, ← Finset.sum_div, Finset.sum_add_distrib]
  simp_rw [fun s => (core_recursion κ v₀ hx t s).1]
  rw [← Nat.cast_sum, sum_visitsBefore]
  rfl

theorem observed_projection (hx : Objective.Explained (enlarged p) X x) :
    projectJoint ∘ observedPair X κ v₀ x =
      observedPair (coreDraws p X) (corePrior κ) (left v₀) x ∘ (fun t => coreCount X t x) := by
  funext t
  refine Prod.ext (core_path κ v₀ hx t) (funext fun s => ?_)
  change (observedPair X κ v₀ x t).2 (.inl s) / total (observedPair X κ v₀ x t).2 = _
  rw [core_total κ v₀ hx t]
  simp only [Function.comp_apply, observedPair, learningFrequency,
    (core_recursion κ v₀ hx t s).1, div_div_div_cancel_right₀ (priorMass_add_time_pos κ t).ne']
  rfl

end CQL.Embedding
