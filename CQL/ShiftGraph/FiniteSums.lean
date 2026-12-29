module

public import CQL.ShiftGraph.Form

/-!
# Finite products, sums and determinants
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp Set Filter
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*}

theorem Form.sum (s : Finset J) {f : ℝ≥0 → E → J → ℝ}
    (h : ∀ i ∈ s, Form (fun t x => f t x i)) :
    Form (fun t x => ∑ i ∈ s, f t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const (E := E) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Form.prod (s : Finset J) {f : ℝ≥0 → E → J → ℝ}
    (h : ∀ i ∈ s, Form (fun t x => f t x i)) :
    Form (fun t x => ∏ i ∈ s, f t x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const (E := E) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Form.det [Fintype J] [DecidableEq J] {M : ℝ≥0 → E → Matrix J J ℝ}
    (h : ∀ i j, Form (fun t x => M t x i j)) : Form (fun t x => (M t x).det) := by
  simp_rw [Matrix.det_apply']
  apply Form.sum
  intro σ _
  refine (Form.const _).mul ?_
  apply Form.prod
  exact fun i _ => h (σ i) i

end CQL.ShiftGraph
