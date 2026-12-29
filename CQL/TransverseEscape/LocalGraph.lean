module

public import CQL.TransverseEscape.Cutoff
public import CQL.TransverseEscape.Tangent

/-!
# A local center-stable graph

December 24, Appendix A, lines 2585–2591.
Cut off the nonlinear remainders after subtracting their linear parts.
The graph for the modified field satisfies the original equation near
zero. Its global regularity will also control large stochastic jumps.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
variable {B : U →L[ℝ] U} {C : Z →L[ℝ] Z} {d : ℝ} {f : U × Z → U} {g : U × Z → Z}

/-- An equilibrium of the remainder system with vanishing linear part. -/
structure Flat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  zero : f 0 = 0
  linear : fderiv ℝ f 0 = 0

theorem small_extensions (hd : 0 < d) (hf : Flat f) (hg : Flat g) :
    ∃ (F : U × Z → U) (G : U × Z → Z) (L K : ℝ),
      F =ᶠ[𝓝 0] f ∧ G =ᶠ[𝓝 0] g ∧ Small F G d L K := by
  have he : 0 < d/4 := by positivity
  obtain ⟨F, L, K, h₁, hl, hk, hb, hs⟩ := cutoff hf.smooth hf.zero hf.linear he
  obtain ⟨G, L', _, h₂, hl', _, hb', _⟩ := cutoff hg.smooth hg.zero hg.linear he
  refine ⟨F, G, max L L', K, h₁, h₂, hd, le_max_of_le_left hl, hk,
    hb.mono le_rfl (le_max_left _ _), hb'.mono le_rfl (le_max_right _ _), hs,
    h₁.eq_of_nhds.trans hf.zero, h₂.eq_of_nhds.trans hg.zero, ?_, ?_⟩
  · rw [h₁.fderiv_eq, hf.linear]
  · rw [h₂.fderiv_eq, hg.linear]

theorem local_graph (hd : 0 < d) (hf : Flat f) (hg : Flat g)
    (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (hc : ∀ x, ⟪x, C x⟫ ≤ d*‖x‖^2) :
    ∃ (M V : ℝ) (φ : Z → U), 0 ≤ M ∧ Candidate φ M V ∧
      ∀ᶠ z in 𝓝 0, B (φ z) + f (φ z, z) = fderiv ℝ φ z (C z + g (φ z, z)) := by
  obtain ⟨F, G, L, K, h₁, h₂, hs⟩ := small_extensions hd hf hg
  obtain ⟨M, V, φ, hm, hφ, ht⟩ := tangent_graph hs hb hc
  refine ⟨M, V, φ, hm, hφ, ?_⟩
  have h : Tendsto (fun z => (φ z, z)) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0:U), (0:Z)))
    simpa [hφ.zero] using (hφ.bounds.diff.continuous.tendsto 0).prodMk_nhds
      (tendsto_id : Tendsto id (𝓝 (0:Z)) (𝓝 0))
  filter_upwards [h.eventually h₁, h.eventually h₂] with z h₁' h₂'
  rw [← h₁', ← h₂']
  exact ht z

end CQL.TransverseEscape
