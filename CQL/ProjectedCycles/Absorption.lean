module

public import CQL.ProjectedCycles.Inward
public import CQL.ProjectedCycles.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform absorption on the printed open square

The bound on entry time holds simultaneously for all initial points of D.
The frequency corresponding to the middle class is then bounded below.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
namespace Centered
variable {p : ℝ → ℝ × ℝ} {a r δ t : ℝ}

theorem square_path (hp : IsIntegralCurveOn p (fun _ => planarDrift β) (Ici 0))
    (h0 : p 0 ∈ Square) : MapsTo p (Ici 0) Square := by
  rw [← field] at hp
  have hz := (centeredTable.lift_plane (centeredTable.stays_feasible hp
    (centeredTable.freq_pos h0)) hp).toJoint
  intro t ht
  simpa only [Function.comp_apply,Θ.project_plane] using
    centeredTable.square_invariant hz (by simpa only [Function.comp_apply,Θ.project_plane] using h0) ht

theorem control (hp : IsIntegralCurveOn p (fun _ => planarDrift β) (Ici 0))
    (h0 : p 0 ∈ Square) (ht : 0 ≤ t) :
    (p 0 ∈ box (margin β) → p t ∈ box (margin β)) ∧
    (Real.log 2 ≤ t → p t ∈ box (margin β)) := by
  have hs := square_path hp h0
  rw [← field] at hp
  have hw := centeredTable.lift_square hs hp
  let f (s : ℝ) := shares β (centeredTable.values (p s))
  have hc : ContinuousOn f (Ici 0) := by
    refine ((smooth_shares β).continuous.comp_continuousOn
      (continuous_fst.comp_continuousOn hw.2.continuousOn)).congr ?_
    intro s hs'
    exact congrArg (shares β) (centeredTable.values_eq (hs hs'))
  have h₁ := scalar_filter (x := Prod.fst ∘ p) (f := Prod.fst ∘ f)
    (margin_bounds β).1 h0.1
    (fun s hs' => (hasFDerivAt_fst (𝕜 := ℝ) (p := p s)).comp_hasDerivWithinAt s
      (hp s hs')) hc.fst (fun _ hu => (targets β (hs hu)).1) ht
  have h₂ := scalar_filter (x := Prod.snd ∘ p) (f := Prod.snd ∘ f)
    (margin_bounds β).1 h0.2
    (fun s hs' => (hasFDerivAt_snd (𝕜 := ℝ) (p := p s)).comp_hasDerivWithinAt s
      (hp s hs')) hc.snd (fun _ hu => (targets β (hs hu)).2) ht
  refine ⟨fun hz => ⟨h₁.1 hz.1,h₂.1 hz.2⟩,?_⟩
  intro hl
  have he : Real.exp (-t) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((Real.log_le_iff_le_exp (by norm_num)).mp hl)
  exact ⟨h₁.2 he,h₂.2 he⟩

theorem absorbing (β : Sensitivity) :
    IsCompact (box (margin β)) ∧ box (margin β) ⊆ Square ∧
    (∀ q ∈ box (margin β), 2 * margin β ≤ 2-q.1-q.2) ∧
    ∀ p : ℝ → ℝ × ℝ, IsIntegralCurveOn p (fun _ => planarDrift β) (Ici 0) →
      (p 0 ∈ box (margin β) → MapsTo p (Ici 0) (box (margin β))) ∧
      (p 0 ∈ Square → MapsTo p (Ici (Real.log 2)) (box (margin β))) := by
  have hb := box_subset (margin_bounds β).1
  refine ⟨isCompact_Icc.prod isCompact_Icc,hb,fun q hq => ?_,?_⟩
  · linarith [hq.1.2,hq.2.2]
  · intro p hp
    refine ⟨fun hz _ ht => (control hp (hb hz) ht).1 hz,?_⟩
    intro hz t ht
    exact (control hp hz ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans ht)).2 ht

end Centered
end CQL.Cycling.Robust
