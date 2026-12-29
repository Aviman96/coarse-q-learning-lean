module

public import CQL.TransverseEscape.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# An Euler graph transform

December 24, Appendix A, lines 2585–2591.
For a positive step `h`, use the inverse linear Euler step `R` only on
the expanding summand. In the complementary coordinate the step is
forward. A fixed graph would therefore be invariant for the Euler map.
We only iterate finitely often. The derivative estimates are uniform as
the step tends to zero.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Uniform bounds, value and tangency at the origin of each graph iterate. -/
structure Candidate (φ : Z → U) (M V : ℝ) : Prop where
  bounds : Bound φ 1 M
  size : ∀ z, ‖φ z‖ ≤ V
  zero : φ 0 = 0
  tangent : fderiv ℝ φ 0 = 0

/-- Conditions on the two nonlinear remainders in the adapted coordinates. -/
structure Small (f : U × Z → U) (g : U × Z → Z) (d L K : ℝ) : Prop where
  pos : 0 < d
  nonneg : 0 ≤ L
  bound : 0 ≤ K
  first : Bound f (d/4) L
  second : Bound g (d/4) L
  size : ∀ x, ‖f x‖ ≤ K
  f0 : f 0 = 0
  g0 : g 0 = 0
  df0 : fderiv ℝ f 0 = 0
  dg0 : fderiv ℝ g 0 = 0

/-- R is the inverse Euler step on the expanding factor. S is the forward step
on the complementary factor. -/
structure StepBounds (R : U →L[ℝ] U) (S : Z →L[ℝ] Z) (h d : ℝ) : Prop where
  pos : 0 < h
  small : h*(2*d+d/4)^2 ≤ d
  fast : ‖R‖ ≤ (1+7*d*h)⁻¹
  slow : ‖S‖ ≤ 1+2*d*h

def graphMap (φ : Z → U) (z : Z) := (φ z, z)

def stepMap (g : U × Z → Z) (S : Z →L[ℝ] Z) (h : ℝ) (φ : Z → U) (z : Z) :=
  S z + h • g (graphMap φ z)

/-- Solve the expanding part of the Euler graph equation using the
previous graph at the new complementary coordinate. -/
def transform (f : U × Z → U) (g : U × Z → Z) (R : U →L[ℝ] U) (S : Z →L[ℝ] Z)
    (h : ℝ) (φ : Z → U) (z : Z) :=
  R (φ (stepMap g S h φ z) - h • f (graphMap φ z))

variable {f : U × Z → U} {g : U × Z → Z} {R : U →L[ℝ] U} {S : Z →L[ℝ] Z}
    {d L K M V h : ℝ} {φ : Z → U}

theorem next_bound (hf : Small f g d L K) (hr : StepBounds R S h d)
    (hm : 0 ≤ M) (hl : 2*L ≤ d*M) (hc : Bound φ 1 M) :
    Bound (transform f g R S h φ) 1 M := by
  have hd := hf.pos
  have hh := hr.pos
  have ht : Bound (graphMap φ) 1 M := hc.graph hm
  have hu := hf.first.comp ht hf.nonneg
  have hv := hf.second.comp ht hf.nonneg
  have hg := (Bound.linear S hr.slow).add (hv.scale hh.le)
  have hw := (hc.comp hg hm).sub (hu.scale hh.le)
  have he := (Bound.linear R hr.fast).comp hw le_rfl
  have hp : 0 < 1+7*d*h := by positivity
  -- With Q = 1 + (2d + d/4)h, the derivative Lipschitz numerator
  -- is M Q² + 2h(L + d M/4). The small-step bound controls its h² term.
  apply he.mono
  · rw [inv_mul_le_iff₀ hp]
    linarith only [mul_pos hd hh]
  · rw [zero_mul, zero_mul, zero_add, inv_mul_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hr.small (show 0 ≤ h*M by positivity),
      mul_le_mul_of_nonneg_right hl hh.le]

theorem next_graph (hf : Small f g d L K) (hr : StepBounds R S h d)
    (hm : 0 ≤ M) (hl : 2*L ≤ d*M) (hv : K ≤ 7*d*V) (hc : Candidate φ M V) :
    Candidate (transform f g R S h φ) M V := by
  have hd := hf.pos
  have hh := hr.pos
  have hx : graphMap φ 0 = 0 := Prod.ext hc.zero rfl
  have hy : stepMap g S h φ 0 = 0 := by
    rw [stepMap, hx, hf.g0, map_zero, smul_zero, zero_add]
  refine ⟨next_bound hf hr hm hl hc.bounds, ?_, ?_, ?_⟩
  · intro z
    unfold transform
    apply (R.le_opNorm _).trans
    apply (mul_le_mul hr.fast _ (norm_nonneg _) (by positivity)).trans
      (show (1+7*d*h)⁻¹ * (V+h*K) ≤ V from
        (inv_mul_le_iff₀ (by positivity)).mpr (by linarith only [mul_le_mul_of_nonneg_left hv hh.le]))
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact add_le_add (hc.size _) (mul_le_mul_of_nonneg_left (hf.size _) hh.le)
  · rw [transform, hy, hx, hc.zero, hf.f0, smul_zero, sub_zero, map_zero]
  · have ht : Differentiable ℝ (graphMap φ) := hc.bounds.diff.prodMk differentiable_id
    have hg : Differentiable ℝ (stepMap g S h φ) :=
      S.differentiable.add ((hf.second.diff.comp ht).const_smul h)
    have hu := (hc.bounds.diff (stepMap g S h φ 0)).hasFDerivAt.comp 0 (hg 0).hasFDerivAt
    have hw := (hf.first.diff (graphMap φ 0)).hasFDerivAt.comp 0 (ht 0).hasFDerivAt
    have he := R.hasFDerivAt.comp 0 (hu.sub (hw.const_smul h))
    apply he.fderiv.trans
    rw [hy, hx, hc.tangent, hf.df0]
    ext x
    simp

end CQL.TransverseEscape
