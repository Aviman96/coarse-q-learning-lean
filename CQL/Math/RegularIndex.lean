module

public import CQL.Math.RegularLocalization
import Mathlib.Tactic.Linarith

/-!
# Count of regular zeros of a bounded perturbation of the identity

The orientation is positive for the identity. The integral with the
localized positive density is unchanged, and each regular zero
contributes one copy with its own sign.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open MeasureTheory Set Metric Function
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι} {B : ℝ}

theorem sum_sign [Fintype ↥(zeros F)] (hF : ContDiff ℝ ∞ F)
    (hB : ∀ x, ‖x - F x‖ ≤ B) (hr : ∀ x ∈ zeros F, jac F x ≠ 0) :
    ∑ i : ↥(zeros F), sign F i = 1 := by
  obtain ⟨U, hU, hsep⟩ := disjoint_charts hF (zeros_finite hF hB hr) hr
  obtain ⟨r, hr0, hs, hcov⟩ := common_radius hF.continuous hB hU
  obtain ⟨a⟩ := transition_exists hr0
  let g := fun x => jac a.lift (F x) * jac F x
  have hg : ∀ x ∉ ⋃ i, U i, g x = 0 := by
    intro x hx
    have hz : jac a.lift (F x) = 0 := by
      by_contra hn
      exact hx (hcov x (a.supported hr0 hn))
    exact mul_eq_zero_of_left hz _
  obtain ⟨hi, he⟩ := localized_integral hF hB a hr0
  have hm (i : ↥(zeros F)) := (hU i).isOpen.measurableSet
  apply mul_right_cancel₀ (a.integral_pos (ι := ι) hr0).ne'
  rw [one_mul, Finset.sum_mul]
  calc
    _ = ∑ i, ∫ x in U i, g x :=
        Finset.sum_congr rfl fun i _ => (chart_integral hF (hU i) a hr0 (hs i)).symm
    _ = ∫ x in ⋃ i, U i, g x :=
        (integral_iUnion_fintype hm hsep (fun _ => hi.integrableOn)).symm
    _ = ∫ x, g x := setIntegral_eq_integral_of_forall_compl_eq_zero hg
    _ = _ := he

theorem signed_partition {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (he : (∑ i, if p i then (1 : ℝ) else -1) = 1) :
    (Finset.univ.filter p).card = (Finset.univ.filter fun i => ¬ p i).card + 1 ∧
      Odd (Fintype.card α) := by
  let t := Finset.univ.filter p
  let s := Finset.univ.filter fun i => ¬ p i
  have hh : (t.card : ℝ) - s.card = 1 := by
    calc
      _ = (∑ _i ∈ t, (1 : ℝ)) - ∑ _i ∈ s, (1 : ℝ) := by simp
      _ = _ := by
        unfold t s
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        conv_rhs => rw [← he]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : p i <;> simp [h]
  have hc : t.card = s.card + 1 := by
    have hu : (t.card : ℝ) = s.card + 1 := by linarith
    exact_mod_cast hu
  have ht : t.card + s.card = Fintype.card α :=
    (Finset.card_filter_add_card_filter_not p).trans Finset.card_univ
  exact ⟨hc, s.card, by omega⟩

theorem odd_zeros (hF : ContDiff ℝ ∞ F) (hB : ∀ x, ‖x - F x‖ ≤ B)
    (hr : ∀ x ∈ zeros F, jac F x ≠ 0) : Odd (zeros F).ncard := by
  let _ : Fintype ↥(zeros F) := (zeros_finite hF hB hr).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (signed_partition (fun i : ↥(zeros F) => 0 < jac F i) (sum_sign hF hB hr)).2

end CQL.Orientation
