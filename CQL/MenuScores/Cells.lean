module

public import CQL.MenuScores.Counting
public import CQL.Probability.ArmCalendar
public import CQL.Core.ObjectiveBenchmarks

/-! # A finite experiment with one label for each score -/

@[expose] public section
noncomputable section

namespace CQL.MenuScores
open Probability

variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  (T : ReducedTree S) (B : Menu T.support → PhysicalMenu I) (f : Valuation I)

def weight (p : PhysicalMenu I) : ℝ :=
  ∑ w, if B w = p then T.parameters.mass w else 0

theorem integrate (g : PhysicalMenu I → ℝ) :
    ∑ p, weight T B p * g p = ∑ w, T.parameters.mass w * g (B w) := by
  simp only [weight,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by simp [ite_mul]

def experiment : ObjectiveModel I I where
  classOf := id
  mass := weight T B
  mass_nonneg _ := Finset.sum_nonneg fun w _ => by
    split
    · exact (T.parameters.mass_pos w).le
    · exact le_rfl
  sum_mass := by simpa only [mul_one,T.parameters.sum_mass] using integrate T B (fun _ => 1)
  implementation := uniformKernel _
  mean := f

theorem label_active (i : I) (w : Menu T.support) (h : i ∈ (B w).val) :
    i ∈ (experiment T B f).activeLabels := by
  rw [ObjectiveModel.mem_activeLabels]
  refine ⟨B w,?_,by simpa [experiment] using h⟩
  change 0 < weight T B (B w)
  rw [weight]
  apply (Finset.sum_pos_iff_of_nonneg ?_).mpr
  · exact ⟨w,Finset.mem_univ _,by simpa using T.parameters.mass_pos w⟩
  · intro j _
    split
    · exact (T.parameters.mass_pos j).le
    · exact le_rfl

def assessed (β : Sensitivity) : ℝ :=
  ∑ w, T.parameters.mass w * ∑ i ∈ (B w).val, logit β f (B w).val i * f i

theorem evaluated (β : Sensitivity) :
    armExpectation (experiment T B f) β f f = assessed T B f β := by
  let g (p : PhysicalMenu I) :=
    ∑ i, logit β f (p.val.image id) i * physicalMean (uniformKernel id) f p i
  change (∑ p, weight T B p * g p) = _
  rw [integrate]
  refine Finset.sum_congr rfl fun w _ => congrArg (T.parameters.mass w * ·) ?_
  unfold g
  simp only [Finset.image_id]
  calc
    _ = ∑ i, logit β f (B w).val i * f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (B w).val
      · rw [physicalMean_of_class_mean (uniformKernel id) f
          (s := i) (c := f i) (fun _ he => congrArg f he) (ψ := B w) (by simpa using hi)]
      · simp [hi]
    _ = _ := (Finset.sum_subset (Finset.subset_univ _) fun _ _ h => by simp [h]).symm

end CQL.MenuScores
