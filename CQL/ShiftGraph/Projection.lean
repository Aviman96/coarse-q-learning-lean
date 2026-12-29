module

public import CQL.ShiftGraph.Exceptional

/-!
# Projection onto translation magnitudes

One equation covers both bad events. The interval alternative
would force a failure already at a rational translation.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

def failures : Set ℝ :=
  {b | ∃ t : ℝ≥0, (t:ℝ) = b ∧ ¬ Valid (along m π d t)}

theorem exact_projection :
    ∃ f : Domain (Axis S) → ℝ, Term f ∧ failures m π d = zeroProjection f := by
  obtain ⟨f,hf,he⟩ := broken_equation m π d
  refine ⟨f,hf,?_⟩
  ext b
  simp only [failures,zeroProjection,mem_ofPred_eq,he,broken_iff]
  rfl

theorem finite_failures
    (h : ∀ q : ℚ, Valid ⟨H,table m (π + (q:ℝ) • d)⟩) :
    (failures m π d).Finite := by
  classical
  obtain ⟨f,hf,he⟩ := exact_projection m π d
  rw [he]
  rcases Projection.unary_projection _ _ hf with hh | ⟨a,b,hab,hsub⟩
  · exact hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
  rw [← he] at hsub
  obtain ⟨t,ht,hn⟩ := hsub ⟨hq,hq'⟩
  exfalso
  apply hn
  unfold along
  rw [ht]
  exact h q

end CQL.ShiftGraph
