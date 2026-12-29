module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Critical values on a regular hypersurface

General support for the second application of Sard's theorem in the proof of
December B.1(iii), lines 2993–2997. We use a local inverse to parametrize a
regular level by the target space. This reduces the nullity assertion to the
equal-dimensional theorem for maps from that space to itself.
-/

@[expose] public section
noncomputable section

namespace CQL.Folds

open Filter Function MeasureTheory Module Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a zero of h in the chart, every kernel vector of the paired derivative
projects to a kernel vector in chart coordinates. The inverse differential
recovers the original vector. -/
private theorem critical_in_chart (P : E →L[ℝ] F) {h : E → ℝ} {L : E → F} {g : F × ℝ → E}
    {y : E} (hy : h y = 0) (dh : DifferentiableAt ℝ h y) (dL : DifferentiableAt ℝ L y)
    (dg : DifferentiableAt ℝ g (P y, 0)) (left : ∀ᶠ z in 𝓝 y, g (P z, h z) = z)
    (hc : ¬ Injective (fderiv ℝ (fun z => (L z, h z)) y)) :
    DifferentiableAt ℝ (fun t => L (g (t, 0))) (P y) ∧
    ¬ Injective (fderiv ℝ (fun t => L (g (t, 0))) (P y)) := by
  let B := fderiv ℝ g (P y, 0)
  have hg : HasFDerivAt g B (P y, h y) := by rw [hy]; exact dg.hasFDerivAt
  have inv : B.comp (P.prod (fderiv ℝ h y)) = ContinuousLinearMap.id ℝ E := by
    have H := hg.comp y (P.hasFDerivAt.prodMk dh.hasFDerivAt)
    have he : id =ᶠ[𝓝 y] g ∘ (fun z => (P z, h z)) := left.mono fun _ he => he.symm
    exact (H.congr_of_eventuallyEq he).unique (hasFDerivAt_id y)
  have hgy : g (P y, 0) = y := by rw [← hy]; exact left.self_of_nhds
  have hL : HasFDerivAt L (fderiv ℝ L y) (g (P y, 0)) := by rw [hgy]; exact dL.hasFDerivAt
  have D : HasFDerivAt (fun t => L (g (t, 0)))
      ((fderiv ℝ L y).comp (B.comp (ContinuousLinearMap.inl ℝ F ℝ))) (P y) :=
    hL.comp (P y) (dg.hasFDerivAt.comp (P y) (hasFDerivAt_prodMk_left (P y) 0))
  refine ⟨D.differentiableAt, ?_⟩
  rw [D.fderiv]
  intro hi
  apply hc
  rw [(dL.hasFDerivAt.prodMk dh.hasFDerivAt).fderiv]
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have hLv : fderiv ℝ L y v = 0 := congrArg Prod.fst hv
  have hhv : fderiv ℝ h y v = 0 := congrArg Prod.snd hv
  have hv' : B (P v, 0) = v := by
    have he : B (P v, fderiv ℝ h y v) = v := DFunLike.congr_fun inv v
    rwa [hhv] at he
  have hP : P v = 0 := by
    apply hi
    rw [map_zero]
    change fderiv ℝ L y (B (P v, 0)) = 0
    rwa [hv']
  rw [← hv', hP]
  exact map_zero B

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Complete a nonzero scalar differential to a linear coordinate system. -/
private theorem exists_projection (hd : finrank ℝ E = finrank ℝ F + 1)
    (A : E →L[ℝ] ℝ) (hne : A ≠ 0) :
    ∃ (P : E →L[ℝ] F) (e : E ≃L[ℝ] F × ℝ), P.prod A = e.toContinuousLinearMap := by
  have hn : A.toLinearMap ≠ 0 := fun h => hne (ContinuousLinearMap.coe_injective h)
  obtain ⟨B,hB⟩ := A.exists_rightInverse_of_surjective (Dual.range_eq_top_of_ne_zero hn)
  let c := ContinuousLinearEquiv.equivOfRightInverse A B (fun t => DFunLike.congr_fun hB t)
  have hk : finrank ℝ A.ker = finrank ℝ F :=
    Nat.add_right_cancel ((Dual.finrank_ker_add_one_of_ne_zero hn).trans hd)
  let k := ContinuousLinearEquiv.ofFinrankEq hk
  let e := (c.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr k)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ F)
  exact ⟨(ContinuousLinearMap.fst ℝ F ℝ).comp e.toContinuousLinearMap, e, rfl⟩

variable [MeasurableSpace F] [BorelSpace F]

private theorem measure_image_critical (μ : Measure F) [μ.IsAddHaarMeasure] (G : F → F) :
    μ (G '' {t | DifferentiableAt ℝ G t ∧ ¬ Injective (fderiv ℝ G t)}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ G)
    (fun _ ht => ht.1.hasFDerivAt.hasFDerivWithinAt) ?_
  intro t ht
  change LinearMap.det (fderiv ℝ G t).toLinearMap = 0
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun h => ht.2 (LinearMap.ker_eq_bot.mp h)

/-- The critical values of L on the regular part of the zero level of h form
a Haar-null set. Noninjectivity of the paired differential detects a nonzero
tangent vector killed by the differential of L. -/
theorem measure_image_critical_hypersurface (μ : Measure F) [μ.IsAddHaarMeasure]
    (hd : finrank ℝ E = finrank ℝ F + 1) {U : Set E} (hU : IsOpen U)
    {L : E → F} {h : E → ℝ} (hL : ContDiffOn ℝ 1 L U) (hh : ContDiffOn ℝ 1 h U) :
    μ (L '' {x | x ∈ U ∧ h x = 0 ∧ fderiv ℝ h x ≠ 0 ∧
      ¬ Injective (fderiv ℝ (fun y => (L y, h y)) x)}) = 0 := by
  let S := {x | x ∈ U ∧ h x = 0 ∧ fderiv ℝ h x ≠ 0 ∧
    ¬ Injective (fderiv ℝ (fun y => (L y, h y)) x)}
  -- Localize the outer measure V ↦ μ (L '' V) using a countable subcover in E.
  refine measure_null_of_locally_null (μ := OuterMeasure.comap L μ.toOuterMeasure) S ?_
  intro x hx
  obtain ⟨P,e,he⟩ := exists_projection hd (fderiv ℝ h x) hx.2.2.1
  let Φ := fun z => (P z, h z)
  have dh := hh.contDiffAt (hU.mem_nhds hx.1)
  have hΦ : ContDiffAt ℝ 1 Φ x := P.contDiff.contDiffAt.prodMk dh
  have DΦ : HasFDerivAt Φ e.toContinuousLinearMap x := by
    rw [← he]
    exact P.hasFDerivAt.prodMk (dh.differentiableAt one_ne_zero).hasFDerivAt
  let g := hΦ.localInverse DΦ one_ne_zero
  have left : ∀ᶠ z in 𝓝 x, g (P z, h z) = z :=
    (hΦ.hasStrictFDerivAt DΦ one_ne_zero).eventually_left_inverse
  have dg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g (P y, h y) :=
    hΦ.continuousAt.eventually ((hΦ.to_localInverse DΦ one_ne_zero).eventually (by simp))
  let G := fun t => L (g (t, 0))
  let C := G '' {t | DifferentiableAt ℝ G t ∧ ¬ Injective (fderiv ℝ G t)}
  refine ⟨L ⁻¹' C, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds left.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds dg] with y hy hleft hdg
    obtain ⟨hyU,hy0,_,hc⟩ := hy
    rw [hy0] at hdg
    refine ⟨P y, critical_in_chart P hy0
      ((hh.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero)
      ((hL.contDiffAt (hU.mem_nhds hyU)).differentiableAt one_ne_zero)
      (hdg.differentiableAt one_ne_zero) hleft hc, ?_⟩
    change L (g (P y, 0)) = L y
    rw [← hy0, hleft.self_of_nhds]
  · change μ (L '' (L ⁻¹' C)) = 0
    exact measure_mono_null (image_preimage_subset L C) (measure_image_critical μ G)

end CQL.Folds
