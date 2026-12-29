module

public import CQL.TransverseEscape.Defect

/-!
# Tangency of the limiting graph

December 24, Appendix A, lines 2585–2591.
The size and derivative bounds are independent of the positive Euler
step. Taking a common limit of values and derivatives gives the exact
tangency equation for the continuous vector field.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {f : U × Z → U} {g : U × Z → Z} {B : U →L[ℝ] U} {C : Z →L[ℝ] Z}
    {d L K M V : ℝ} {φ : Z → U}

theorem graph_tangency {l : Filter ℝ} [l.NeBot] (ht : Tendsto id l (𝓝 (0:ℝ)))
    (hf : Small f g d L K) {X : ℝ → Z → U}
    (hx : ∀ z, Tendsto (fun i => X i z) l (𝓝 (φ z)))
    (hd : ∀ z, Tendsto (fun i => fderiv ℝ (X i) z) l (𝓝 (fderiv ℝ φ z)))
    (ha : ∀ᶠ h in l, ∀ z, ‖defect B C f g (X h) z‖ ≤
      h * (1+h*‖B‖ + M * ‖along C g (X h) z‖^2)) (z : Z) :
    B (φ z) + f (φ z, z) = fderiv ℝ φ z (C z + g (φ z, z)) := by
  have hw : Tendsto (fun i => graphMap (X i) z) l (𝓝 (graphMap φ z)) :=
    (hx z).prodMk_nhds tendsto_const_nhds
  have hu := (hf.first.diff.continuous.tendsto _).comp hw
  have hv : Tendsto (fun i => along C g (X i) z) l (𝓝 (along C g φ z)) :=
    tendsto_const_nhds.add ((hf.second.diff.continuous.tendsto _).comp hw)
  have he : Tendsto (fun i => defect B C f g (X i) z) l (𝓝 (defect B C f g φ z)) :=
    (((B.continuous.tendsto _).comp (hx z)).add hu).sub (apply_limit (hd z) hv)
  have hb : Tendsto (fun h => h * (1+h*‖B‖ + M * ‖along C g (X h) z‖^2)) l (𝓝 0) := by
    have hh := ht.mul (((ht.mul_const ‖B‖).const_add 1).add ((hv.norm.pow 2).const_mul M))
    simpa only [zero_mul, id_eq] using hh
  have hz : defect B C f g φ z = 0 := norm_eq_zero.mp
    (le_antisymm (le_of_tendsto_of_tendsto he.norm hb (ha.mono fun _ h => h z)) (norm_nonneg _))
  exact sub_eq_zero.mp hz

theorem tangent_graph [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    (hf : Small f g d L K) (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (hc : ∀ x, ⟪x, C x⟫ ≤ d*‖x‖^2) :
    ∃ (M V : ℝ) (φ : Z → U), 0 ≤ M ∧ Candidate φ M V ∧
      ∀ z, B (φ z) + f (φ z, z) = fderiv ℝ φ z (C z + g (φ z, z)) := by
  classical
  have hd := hf.pos
  have hl := hf.nonneg
  have hk := hf.bound
  let M := (2*L)/d
  let V := K/(7*d)
  have hm : 0 ≤ M := by unfold M; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hl' : 2*L ≤ d*M := by unfold M; rw [mul_div_cancel₀ _ hd.ne']
  have hv' : K ≤ 7*d*V := by
    unfold V
    rw [mul_div_cancel₀ _ (show 7*d ≠ 0 by positivity)]
  -- One refinement of the right-hand limit suffices for all z, since
  -- both the graph values and derivative values have compact closures.
  let l := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hr : (l : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have ht : Tendsto id (l : Filter ℝ) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left (hr.trans nhdsWithin_le_nhds)
  have hu (c : ℝ) : ∀ᶠ h in (l : Filter ℝ), h*c ≤ d := by
    have hh : Tendsto (fun h => h*c) (l : Filter ℝ) (𝓝 (0:ℝ)) := by
      simpa only [zero_mul, id_eq] using ht.mul_const c
    exact (hh.eventually (gt_mem_nhds hd)).mono fun _ h => le_of_lt h
  let P (h : ℝ) (φ : Z → U) := Candidate φ M V ∧
    ∀ z, ‖defect B C f g φ z‖ ≤ h * (1+h*‖B‖ + M * ‖along C g φ z‖^2)
  let X (h : ℝ) := Classical.epsilon (P h)
  have hp : ∀ᶠ h in (l : Filter ℝ), P h (X h) := by
    have hn : ∀ᶠ h in (l : Filter ℝ), 0 < h := hr self_mem_nhdsWithin
    filter_upwards [hn, hu ((2*d+d/4)^2), hu (‖C‖^2)] with h hh hu' hs
    exact Classical.epsilon_spec (show ∃ φ, P h φ from small_step hf hm hl' hv' hv hb hc hh hu' hs)
  obtain ⟨φ, hφ, h₁, h₂⟩ := compact_graph (X := X) (V := V) hm (hp.mono fun _ h => h.1)
  exact ⟨M, V, φ, hm, hφ, graph_tangency ht hf h₁ h₂ (M := M) (hp.mono fun _ h => h.2)⟩

end CQL.TransverseEscape
