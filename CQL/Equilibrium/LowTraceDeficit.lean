module

public import CQL.Core.Assessment

/-!
# December D.11, weighted deficit

A modal selector picks any class of maximal probability on each
supported menu. The deficit is still defined for arbitrary selectors,
as used in the comparison with the frozen policy.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- All most-probable choices are admitted, including ties. -/
def IsModalSelector (q : ChoiceProfile H) (a : Selector H) : Prop :=
  ∀ ω i, i ∈ ω.val → q.val ω i ≤ q.val ω (a ω).val

theorem modalSelector_exists (q : ChoiceProfile H) : ∃ a : Selector H, IsModalSelector q a := by
  let m := fun ω : Menu H => exists_max_image ω.val (q.val ω) (H.menu_ne ω.val ω.property)
  exact ⟨fun ω => ⟨(m ω).choose, (m ω).choose_spec.1⟩, fun ω => (m ω).choose_spec.2⟩

/-- Each row's deficit dominates every coordinate error. -/
theorem modal_coordinate_bound (q : ChoiceProfile H) (a : Selector H) (ω : Menu H) (i : S) :
    |q.val ω i - (pureProfile a).val ω i| ≤ 1 - q.val ω (a ω).val := by
  rw [pureProfile_apply]
  by_cases hi : i = (a ω).val
  · rw [ite_eq_left hi, hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (q.le_one _ _))]
  rw [ite_eq_right hi, sub_zero, abs_of_nonneg (q.nonneg _ _), le_sub_iff_add_le]
  have h := (sum_le_sum_of_subset_of_nonneg (f := q.val ω)
    (subset_univ ({i,(a ω).val} : Finset S)) (fun j _ _ => q.nonneg ω j)).trans_eq
      (q.sum_row_univ ω)
  rwa [sum_pair hi] at h

theorem row_deficit_le (q : ChoiceProfile H) (a : Selector H) (ha : IsModalSelector q a)
    (ω : Menu H) :
    1 - q.val ω (a ω).val ≤ ∑ i, q.val ω i * (1 - q.val ω i) := by
  calc
    _ = ∑ i, q.val ω i * (1 - q.val ω (a ω).val) := by
      rw [← sum_mul, q.sum_row_univ, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (q.nonneg _ _)
      by_cases hi : i ∈ ω.val
      · exact ha ω i hi
      · rw [q.of_notMem ω hi]
        exact q.nonneg _ _

variable (T : ReducedTree S) (q : ChoiceProfile T.support) (a : Selector T.support)

def selectorDeficit : ℝ := ∑ ω, T.parameters.mass ω * (1 - q.val ω (a ω).val)

theorem weighted_row_le_deficit (ω : Menu T.support) :
    T.parameters.mass ω * (1 - q.val ω (a ω).val) ≤ selectorDeficit T q a :=
  single_le_sum (f := fun ν => T.parameters.mass ν * (1 - q.val ν (a ν).val))
    (fun ν _ => mul_nonneg (T.parameters.mass_pos ν).le (sub_nonneg.mpr (q.le_one _ _)))
    (mem_univ ω)

theorem selectorDeficit_le (ha : IsModalSelector q a) :
    selectorDeficit T q a ≤ ∑ i, ∑ ω, T.parameters.mass ω * (q.val ω i * (1 - q.val ω i)) := by
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (row_deficit_le q a ha ω) (T.parameters.mass_pos ω).le

end CQL.HighSingleton
