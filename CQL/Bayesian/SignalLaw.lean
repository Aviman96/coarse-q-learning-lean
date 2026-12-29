module

public import CQL.Bayesian.LogLikelihood
public import CQL.Bayesian.LawStream
import Mathlib.Tactic.Ring

/-!
# Relative entropy with a recorded recommendation signal

Keeping a signal with known probabilities in both laws gives exactly
the expected loss over the original plans when recommendations are
followed. The equality is in the extended reals, including infinite loss.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
namespace Law

variable {I B : Type*} [Fintype I] [Fintype B] (p : Law I) (P Q : I → Law B)

def recorded (P : I → Law B) : Law (p.Live × B) :=
  outcome p.liveWeights (fun z => P z.val)

theorem recorded_mass (z : p.Live) (b : B) :
    (p.recorded P).mass (z,b) = p.mass z.val * (P z.val).mass b := rfl

theorem recorded_covered :
    (p.recorded P).Covered (p.recorded Q) ↔ p.FiniteRisk P Q := by
  constructor
  · intro h i hi b hb
    let z : p.Live := ⟨i,hi⟩
    exact (mul_pos_iff_of_pos_left hi).mp (h (z,b) (mul_pos hi hb))
  · rintro h ⟨z,b⟩ hb
    exact mul_pos z.property (h z.val z.property b ((mul_pos_iff_of_pos_left z.property).mp hb))

theorem recorded_divergence (h : p.FiniteRisk P Q) :
    (p.recorded P).divergence (p.recorded Q) = p.risk P Q := by
  unfold divergence risk
  rw [Fintype.sum_prod_type, ← p.reduce (fun i => (P i).divergence (Q i))]
  apply Finset.sum_congr rfl
  intro z _
  rw [divergence, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [recorded_mass, recorded_mass]
  rcases ((P z.val).nonneg b).eq_or_lt with he | hp
  · simp [← he]
  have hq := h z.val z.property b hp
  rw [Real.log_mul z.property.ne' hp.ne', Real.log_mul z.property.ne' hq.ne']
  ring

theorem recorded_kl :
    (p.recorded P).kl (p.recorded Q) = p.expectedKL P Q := by
  classical
  by_cases h : p.FiniteRisk P Q
  · simp [kl, expectedKL, recorded_covered, h, p.recorded_divergence P Q h]
  · simp [kl, expectedKL, recorded_covered, h]

end Law

namespace Model
variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
variable {T : ReducedTree S} (D : Model T Y)

abbrev Contingent (α : Law (Selector T.support)) := α.Live → Selector T.support

def follow (α : Law (Selector T.support)) : Contingent α := fun z => z.val

def trueLaw (α : Law (Selector T.support)) (F : Contingent α) :
    Law (α.Live × Menu T.support × Y) :=
  outcome α.liveWeights (fun z => D.objective (F z))

def proposedLaw (α : Law (Selector T.support)) (F : Contingent α) (q : S → Law Y) :
    Law (α.Live × Menu T.support × Y) :=
  outcome α.liveWeights (fun z => D.subjectiveLaw q (F z))

theorem recorded_minimizer {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}
    (h : Marginals α σ) (q : S → Law Y) :
    (∀ r, (D.trueLaw α (follow α)).kl (D.proposedLaw α (follow α) q) ≤
      (D.trueLaw α (follow α)).kl (D.proposedLaw α (follow α) r)) ↔ q = D.pool σ := by
  change (∀ r, (α.recorded D.objective).kl (α.recorded (D.subjectiveLaw q)) ≤
    (α.recorded D.objective).kl (α.recorded (D.subjectiveLaw r))) ↔ _
  simp_rw [Law.recorded_kl]
  exact D.minimizer h q

end Model
end CQL.Bayesian
