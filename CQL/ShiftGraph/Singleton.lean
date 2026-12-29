module

public import CQL.ShiftGraph.Generic

/-!
# Generic baseline payoffs for the negative singleton shift

December 24, lines 4823–4828 and 4906–4917. Fix the positive menu
distribution. The generic set and cutoff precede the choice of z.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)
open HighSingleton

def negativeSingleton (H : MenuSupport S) (i : Incidence H) : ℝ :=
  if i.1.val = {i.2.val} then -1 else 0

theorem shift_identity (t : ℝ≥0) :
    along m π (negativeSingleton H) t = shift ⟨H,table m π⟩ (-(t:ℝ)) := by
  have he : π + (t:ℝ) • negativeSingleton H =
      fun i : Incidence H => π i + if i.1.val = {i.2.val} then -(t:ℝ) else 0 := by
    funext i
    by_cases h : i.1.val = {i.2.val} <;> simp [negativeSingleton,h]
  rw [along,he]
  rfl

theorem generic_shifts (hc : GraphConnected H) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ p ∈ U, ∃ Z : ℝ, Z ≤ 0 ∧ ∀ z < Z, GenericGraph (shift ⟨H,table m p⟩ z) := by
  obtain ⟨U,hu,hv,hh⟩ := generic_ray m (negativeSingleton H) hc
  refine ⟨U,hu,hv,?_⟩
  intro p hp
  obtain ⟨B,hB,h⟩ := (hh p hp).2
  refine ⟨-B,neg_nonpos.mpr hB,?_⟩
  intro z hz
  let t : ℝ≥0 := ⟨-z,by linarith⟩
  have ht : B < (t:ℝ) := by change B < -z; linarith
  have he := h t ht
  rw [shift_identity,show (t:ℝ) = -z from rfl,neg_neg] at he
  exact he

end CQL.ShiftGraph
