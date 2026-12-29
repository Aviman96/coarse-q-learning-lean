module

public import CQL.TransverseEscape.TruncationCenter
import Mathlib.Tactic.NormNum

/-!
# Conditional error of centered truncation

December 24, Appendix A, lines 2606–2616. The same deterministic
vanishing tail bounds both errors. No rate of disappearance is used.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open Probability Avoidance ExpandingVariation GenericSelection MeasureTheory Filter Set
open scoped Topology

variable {Ω E : Type*} {m m' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure P]
    {U : Ω → E} {b C a : ℝ}

/-- The factor four allows the product norm on the original innovation.
The first moment uses the uninflated tail bound. -/
theorem MomentBounds.loss (h : MomentBounds P m m' U C) (hmm : m ≤ m')
    (hm' : m' ≤ mΩ) (hb : 0 < b)
    (ht : P[fun x => if b < ‖U x‖ then ‖U x‖^2 else 0 | m] ≤ᵐ[P] fun _ => a) :
    let D := U - centeredTruncation P m U b
    MemLp D 2 P ∧
    (P[fun x => ‖D x‖^2 | m] ≤ᵐ[P] fun _ => 4*a) ∧
    (P[fun x => ‖D x‖ | m] ≤ᵐ[P] fun _ => 2*a/b) := by
  intro D
  let s := {x | ‖U x‖ ≤ b}
  let Q := sᶜ.indicator U
  have hs : MeasurableSet s := hm' _ (h.known (measurableSet_le measurable_norm measurable_const))
  have hq : MemLp Q 2 P := h.moment.indicator hs.compl.nullMeasurableSet
  have hi := hq.integrable one_le_two
  have hm := hmm.trans hm'
  have he : D =ᵐ[P] Q - P[Q | m] := Variation.complement h.moment h.centered hs
  have hu : P[fun x => ‖Q x‖^2 | m] ≤ᵐ[P] fun _ => a := by
    have eq : (fun x => ‖Q x‖^2) = fun x => if b < ‖U x‖ then ‖U x‖^2 else 0 := by
      funext x
      by_cases hx : b < ‖U x‖ <;> simp [Q,s,hx,not_le]
    rw [eq]
    exact ht
  have hl := Variation.scale_le (K := b⁻¹) hi.norm hq.norm.integrable_sq (fun x => by
    by_cases hx : x ∈ sᶜ
    · have hb' : b ≤ ‖U x‖ := (lt_of_not_ge (show ¬ ‖U x‖ ≤ b from hx)).le
      rw [show Q x = U x from indicator_of_mem hx _,inv_mul_eq_div,le_div_iff₀ hb,sq]
      exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
    · simp [Q,hx]) m
  refine ⟨h.moment.sub (h.truncate hmm hm' b).moment,?_,?_⟩
  · have eq : (fun x => ‖D x‖^2) =ᵐ[P] fun x => ‖(Q - P[Q | m]) x‖^2 := by
      filter_upwards [he] with x hx using by rw [hx]
    refine (condExp_congr_ae eq).le.trans ?_
    filter_upwards [Variation.center_sq hm hq,hu] with x hx hy
    exact hx.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  · have eq : (fun x => ‖D x‖) =ᵐ[P] fun x => ‖(Q - P[Q | m]) x‖ := by
      filter_upwards [he] with x hx using by rw [hx]
    refine (condExp_congr_ae eq).le.trans ?_
    filter_upwards [Variation.center_norm hm hi,hl,hu] with x hx hy hz
    rw [inv_mul_eq_div] at hy
    rw [mul_div_assoc]
    exact hx.trans (mul_le_mul_of_nonneg_left
      (hy.trans (div_le_div_of_nonneg_right hz hb.le)) (by norm_num))

end CQL.TransverseEscape
