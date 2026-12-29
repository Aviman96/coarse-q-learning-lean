module

public import CQL.TransverseEscape.Chart
public import CQL.TransverseEscape.MomentData

/-!
# Measurability of the inverse one-step operator

December 24, Appendix A, lines 2628–2633.
Restrict the inversion map to the invertible operators, where it is
continuous. A positive lower bound supplies invertibility on each path.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]

theorem invertible_of_lower {L : U →L[ℝ] U} {s : ℝ} (hs : 0 < s)
    (hl : ∀ x, s * ‖x‖ ≤ ‖L x‖) : L.IsInvertible ∧ ‖L.inverse‖ ≤ s⁻¹ := by
  obtain ⟨R, hr, h₁, h₂⟩ := expansion_inverse hs hl
  have ha : L.comp R = ContinuousLinearMap.id ℝ U := ContinuousLinearMap.ext h₁
  have hb : R.comp L = ContinuousLinearMap.id ℝ U := ContinuousLinearMap.ext h₂
  exact ⟨.of_inverse ha hb, by rw [ContinuousLinearMap.inverse_eq ha hb]; exact hr⟩

theorem inverse_known {m : MeasurableSpace Ω} {B : Ω → U →L[ℝ] U}
    (hb : StronglyMeasurable[m] B) (hi : ∀ x, (B x).IsInvertible) :
    StronglyMeasurable[m] (fun x => (B x).inverse) := by
  let S := {L : U →L[ℝ] U | L.IsInvertible}
  let f : Ω → S := fun x => ⟨B x, hi x⟩
  let g : S → U →L[ℝ] U := fun L => L.val.inverse
  have hc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h : x.val.IsInvertible := x.property
    exact (h.contDiffAt_map_inverse (n := 1)).continuousAt.comp continuous_subtype_val.continuousAt
  have hs : StronglyMeasurable[m] f :=
    (Embedding.comp_stronglyMeasurable_iff (f := f) Topology.IsEmbedding.subtypeVal).mp hb
  exact hc.comp_stronglyMeasurable hs

omit [FiniteDimensional ℝ U] in
theorem compose_known {m : MeasurableSpace Ω} {B R : Ω → U →L[ℝ] U}
    (hb : StronglyMeasurable[m] B) (hr : StronglyMeasurable[m] R) :
    StronglyMeasurable[m] (fun x => (B x).comp (R x)) := by
  have h : Continuous (fun p : (U →L[ℝ] U) × (U →L[ℝ] U) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact h.comp_stronglyMeasurable (hb.prodMk hr)

end CQL.TransverseEscape
