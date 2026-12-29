module

public import CQL.TransverseEscape.Move
public import CQL.TransverseEscape.Perturb

/-!
# The factored drift in the original space

December 24, Appendix A, lines 2585–2592.
Pull the transverse equation back by the centered linear chart. Only
the equation is local. The graph and the coefficient are defined on
their full spaces.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    {F : E → E} {p : E} {d : ℝ} {T : E ≃L[ℝ] (U × Z)}
    {B : U →L[ℝ] U} {C : Z →L[ℝ] Z}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem centered_equation
    (hj : ∀ w, transport T (fderiv ℝ F p).toLinearMap w = (B w.1, C w.2)) (x : E) :
    let w := shift p T x
    let r := nonlinear T p F w
    T (F x) = (B w.1+r.1, C w.2+r.2) := by
  intro w r
  change T (F x) = (B w.1, C w.2) + r
  rw [← hj]
  dsimp only [r, nonlinear]
  rw [show p + T.symm w = x by
    change p + T.symm (T (x-p)) = x
    rw [T.symm_apply_apply]
    abel]
  abel

/-- Form of the continuous vector field in the new transverse variable. -/
theorem ambient_equation (hf : ContDiffAt ℝ 2 F p) (h0 : F p = 0) (hd : 0 < d)
    (hj : ∀ w, transport T (fderiv ℝ F p).toLinearMap w = (B w.1, C w.2))
    (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (hc : ∀ x, ⟪x, C x⟫ ≤ d*‖x‖^2) :
    ∃ (M V : ℝ) (φ : Z → U) (A : E → U →L[ℝ] U),
      0 ≤ M ∧ Candidate φ M V ∧ Continuous A ∧ A p = B ∧
      ∀ᶠ x in 𝓝 p, fderiv ℝ (coordinate p T φ) x (F x) = A x (coordinate p T φ x) := by
  have hn := nonlinear_flat T hf h0
  obtain ⟨M, V, φ, A, hm, hφ, ha, ha₀, h⟩ := straighten hd
    (hn.after (ContinuousLinearMap.fst ℝ U Z)) (hn.after (ContinuousLinearMap.snd ℝ U Z)) hb hc
  let S := shift p T
  have hs : Continuous S := (shift_bound (T := T) (p := p)).diff.continuous
  have hs0 : S p = 0 := shift_zero
  have ht : Tendsto S (𝓝 p) (𝓝 0) := hs0 ▸ hs.tendsto p
  refine ⟨M, V, φ, A ∘ S, hm, hφ, ha.comp hs, by rw [Function.comp_apply, hs0, ha₀], ?_⟩
  filter_upwards [ht.eventually h] with x hx
  rw [hφ.coordinate_derivative hm, centered_equation hj x]
  exact hx

end CQL.TransverseEscape
