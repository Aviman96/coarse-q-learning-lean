module

public import CQL.TransverseEscape.Straight

/-!
# Factorization of the transverse drift

December 24, Appendix A, lines 2589–2592.
Subtract the tangency identity at the point on the graph with the same
second coordinate. The two nonlinear differences have continuous
operator factors, and both factors vanish at the equilibrium.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {φ : Z → U} {M V d L K : ℝ} {B : U →L[ℝ] U} {C : Z →L[ℝ] Z}
    {f : U × Z → U} {g : U × Z → Z}

/-- The two averaged derivatives act in the expanding variable alone.
The factor Dφ depends only on the fixed complementary coordinate. -/
def coefficient (B : U →L[ℝ] U) (f : U × Z → U) (g : U × Z → Z)
    (φ : Z → U) (w : U × Z) : U →L[ℝ] U :=
  B + across f φ w - (fderiv ℝ φ w.2).comp (across g φ w)

theorem Small.continuous_coefficient (hs : Small f g d L K) (hm : 0 ≤ M)
    (hφ : Candidate φ M V) : Continuous (coefficient B f g φ) :=
  (continuous_const.add (hs.first.continuous_across hs.nonneg hφ)).sub
    (((hφ.bounds.continuous_derivative hm).comp continuous_snd).clm_comp
      (hs.second.continuous_across hs.nonneg hφ))

theorem Small.coefficient_zero [CompleteSpace U] [CompleteSpace Z]
    (hs : Small f g d L K) (hφ : Candidate φ M V) :
    coefficient B f g φ 0 = B := by
  rw [coefficient, hφ.across_zero hs.df0, hφ.across_zero hs.dg0]
  simp

theorem Small.equation [CompleteSpace U] [CompleteSpace Z]
    (hs : Small f g d L K) (hφ : Candidate φ M V)
    (ht : ∀ z, B (φ z) + f (φ z, z) = fderiv ℝ φ z (C z + g (φ z, z))) (w : U × Z) :
    fderiv ℝ (transverse φ) w (B w.1 + f w, C w.2 + g w) =
      coefficient B f g φ w (transverse φ w) := by
  rw [hφ.derivative, coefficient, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    hs.first.across_mul hs.nonneg, hs.second.across_mul hs.nonneg]
  simp only [retract, transverse, map_add, map_sub]
  have h := ht w.2
  rw [map_add] at h
  rw [← sub_eq_iff_eq_add.mpr h.symm]
  abel

theorem straighten [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]
    (hd : 0 < d) (hf : Flat f) (hg : Flat g)
    (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (hc : ∀ x, ⟪x, C x⟫ ≤ d*‖x‖^2) :
    ∃ (M V : ℝ) (φ : Z → U) (A : U × Z → U →L[ℝ] U),
      0 ≤ M ∧ Candidate φ M V ∧ Continuous A ∧ A 0 = B ∧
      ∀ᶠ w in 𝓝 (0 : U × Z), fderiv ℝ (transverse φ) w (B w.1 + f w, C w.2 + g w) =
        A w (transverse φ w) := by
  obtain ⟨F, G, L, K, h₁, h₂, hs⟩ := small_extensions hd hf hg
  obtain ⟨M, V, φ, hm, hφ, ht⟩ := tangent_graph hs hb hc
  refine ⟨M, V, φ, coefficient B F G φ, hm, hφ, hs.continuous_coefficient hm hφ,
    hs.coefficient_zero hφ, ?_⟩
  filter_upwards [h₁, h₂] with w h₁' h₂'
  rw [← h₁', ← h₂']
  exact hs.equation hφ ht w

end CQL.TransverseEscape
