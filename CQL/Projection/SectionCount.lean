module

public import CQL.Projection.ZeroDegree
public import CQL.Projection.IsolatedPerturbations
import Mathlib.Tactic.Linarith

/-!
# Comparing regular intersections by a signed count

Any sample of roots having the prescribed sign injects into a set of
size at most the number of roots with the other sign. Those latter
roots will be supported on a second surface.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Function
open scoped ContDiff

variable {ι J : Type*} [Fintype ι] {F G : Space ι → Space ι} {N : ℕ}

omit [Fintype ι] in
private theorem sign_card {s : ℝ} (hs : s = 1 ∨ s = -1)
    [Fintype ↥(zeros F)] (hr : ∀ x ∈ zeros F, jac F x ≠ 0)
    (ht : ∑ j : ↥(zeros F), sign F j = 0) :
    (Finset.univ.filter fun j : ↥(zeros F) => 0 < s * jac F j).card =
      (Finset.univ.filter fun j : ↥(zeros F) => ¬ 0 < s * jac F j).card := by
  let p := fun j : ↥(zeros F) => 0 < s * jac F j
  let t := Finset.univ.filter p
  let u := Finset.univ.filter fun j => ¬ p j
  have he : (t.card : ℝ) - u.card = 0 := by
    calc
      _ = (∑ _j ∈ t, (1 : ℝ)) - ∑ _j ∈ u, (1 : ℝ) := by simp
      _ = s * ∑ j : ↥(zeros F), sign F j := by
        unfold t u
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hh := hr j j.property
        rcases hs with rfl | rfl <;> rcases lt_or_gt_of_ne hh with h | h <;>
          simp [p,sign,h,not_lt.mpr h.le]
      _ = 0 := by rw [ht,mul_zero]
  have h := sub_eq_zero.mp he
  exact Nat.cast_injective (R := ℝ) h

theorem compare_faces {i : ι} {B s : ℝ} (hs : s = 1 ∨ s = -1)
    (hF : ContDiff ℝ ∞ F) (hb : 0 ≤ B)
    (hB : ∀ x, B < ‖x‖ → F x i < 0) (hr : ∀ x ∈ zeros F, jac F x ≠ 0)
    (hg : ∀ x ∈ zeros F, ¬ 0 < s * jac F x → G x = 0 ∧ jac G x ≠ 0)
    (hN : Bound G N) [Fintype J] {y : J → Space ι} (hi : Injective y)
    (hy : ∀ j, F (y j) = 0 ∧ 0 < s * jac F (y j)) : Fintype.card J ≤ N := by
  classical
  obtain ⟨hf,ht⟩ := balance hF hb hB hr
  let _ := hf.fintype
  let p := fun j : ↥(zeros F) => 0 < s * jac F j
  let t := Finset.univ.filter p
  let u := Finset.univ.filter fun j => ¬ p j
  let a : J → ↥t := fun j => ⟨⟨y j,(hy j).1⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hy j).2⟩⟩
  have ha : Injective a := fun _ _ h => hi (congrArg (fun z : ↥t => z.val.val) h)
  let b : ↥u → Space ι := fun z => z.val.val
  have hb' : Injective b := fun _ _ h => Subtype.ext (Subtype.ext h)
  have he : t.card = u.card := sign_card hs hr ht
  calc
    _ ≤ Fintype.card ↥t := Fintype.card_le_of_injective a ha
    _ = Fintype.card ↥u := by rw [Fintype.card_coe,Fintype.card_coe,he]
    _ ≤ N := hN.le_card hb' fun j =>
      hg _ j.val.property (Finset.mem_filter.mp j.property).2

end CQL.Projection
