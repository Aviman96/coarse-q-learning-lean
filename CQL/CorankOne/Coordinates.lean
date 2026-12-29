module

public import CQL.CorankOne.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # A parameterized residual with a kernel coordinate -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Filter Function
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H B : E → E} {u : E →L[ℝ] ℝ} {p : E}

def family (H B : E → E) (x : E × ℝ) : E := H x.1 + x.2 • B x.1

def augment (H B : E → E) (u : E →L[ℝ] ℝ) (p : E) (x : E × ℝ) : E × ℝ :=
  (family H B x,u (x.1 - p))

theorem augment_zero (h : H p = 0) : augment H B u p (p,0) = 0 := by
  simp [augment,family,h]

theorem augment_smooth (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (augment H B u p) :=
  ((h.comp contDiff_fst).add (contDiff_snd.smul (k.comp contDiff_fst))).prodMk
    (u.contDiff.comp (contDiff_fst.sub contDiff_const))

theorem augment_regular (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B)
    (hu : Detects (fderiv ℝ H p) u)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap) :
    Injective (fderiv ℝ (augment H B u p) (p,0)) := by
  let z : E × ℝ := (p,0)
  have ha : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E ℝ) z := hasFDerivAt_fst
  have hd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E ℝ) z := hasFDerivAt_snd
  have hh := (h.differentiable (by simp) p).hasFDerivAt.comp z ha
  have hk := (k.differentiable (by simp) p).hasFDerivAt.comp z ha
  have he := (hh.add (hd.smul hk)).prodMk (u.hasFDerivAt.comp z (ha.sub_const p))
  apply augmented_injective hu hb
  intro v
  rw [show fderiv ℝ (augment H B u p) (p,0) = _ from he.fderiv]
  simp [ContinuousLinearMap.prod_apply,z]

variable [FiniteDimensional ℝ E]

theorem inverse (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B) (hz : H p = 0)
    (hu : Detects (fderiv ℝ H p) u)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap) :
    ∃ g : E × ℝ → E × ℝ, g 0 = (p,0) ∧ (∀ᶠ z in 𝓝 0, ContinuousAt g z) ∧
      (∀ᶠ y in 𝓝 (p,(0:ℝ)), g (augment H B u p y) = y) ∧
      (∀ᶠ z in 𝓝 0, augment H B u p (g z) = z) := by
  let L := (fderiv ℝ (augment H B u p) (p,0)).toLinearMap
  have hi : Injective L := augment_regular h k hu hb
  let e := (LinearEquiv.ofBijective L
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hc : ContDiff ℝ ∞ (augment H B u p) := augment_smooth h k
  have hd : HasStrictFDerivAt (augment H B u p) (e : E × ℝ →L[ℝ] E × ℝ) (p,0) :=
    hc.hasStrictFDerivAt (by simp)
  have he := hd.mem_toOpenPartialHomeomorph_source
  have ht := hd.toOpenPartialHomeomorph.map_source he
  have h0 : augment H B u p (p,0) = 0 := augment_zero hz
  let G := hd.toOpenPartialHomeomorph
  have hG : G (p,0) = 0 := h0
  refine ⟨G.symm,?_,?_,?_,?_⟩
  · rw [← hG]
    exact G.left_inv he
  · rw [← hG]
    filter_upwards [G.open_target.mem_nhds ht] with y hy
    exact G.symm.continuousAt hy
  · filter_upwards [G.open_source.mem_nhds he] with y hy
    exact G.left_inv hy
  · rw [← hG]
    filter_upwards [G.open_target.mem_nhds ht] with y hy
    exact G.right_inv hy

end CQL.CorankOne
