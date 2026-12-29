module

public import CQL.Equilibrium.ScaledSpectrum
public import CQL.Equilibrium.ScaledFocus
import Mathlib.Topology.Instances.Matrix

/-!
# An analytic branch with exactly two unstable eigenvalues

The neighborhood is chosen jointly in the primitive parameters and
inverse sensitivity before the common threshold is chosen. The assertion
does not impose a uniqueness requirement.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled

open Set Filter
open scoped Topology ComplexConjugate
variable {H : MenuSupport (Fin 3)}

theorem continuous_plane : Continuous (fun z : Parameters H × Three => plane z.1 z.2) := by
  apply continuous_matrix
  intro i j
  simp only [plane,relative_entries,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
  have hu : Continuous (fun z : Parameters H × Three =>
      fderiv ℝ (assessment (plant z.1) 1) z.2 (Pi.single j.castSucc (1:ℝ))) :=
    (continuous_unit_derivative (H := H)).clm_apply continuous_const
  exact ((continuous_apply i.castSucc).comp hu).sub ((continuous_apply (2:Fin 3)).comp hu)

def UnstablePair (p : Parameters H) (β : Sensitivity) (v : Three) : Prop :=
  ∃ z : ℂ, 0 < z.re ∧ 0 < z.im ∧
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift (plant p) β) v).toLinearMap =
      {z,conj z} + {-1} ∧
    complexCharacteristicRoots (fderiv ℝ
      (relativeJointDrift (plant p) β (v,propensity (plant p) β v)) 0).toLinearMap =
      {z,conj z} + Multiset.replicate 3 (-1)

theorem unstable (p : Parameters H) (y : Three) {β : Sensitivity} (hβ : 0 < (β : ℝ))
    (he : assessment (plant p) 1 y = value 2 (β : ℝ)⁻¹ y)
    (ht : 2 * (β : ℝ)⁻¹ < (plane p y).trace)
    (hd : (plane p y).trace ^ 2 < 4 * (plane p y).det) :
    IsSVE (plant p) β (value 2 (β : ℝ)⁻¹ y) ∧ UnstablePair p β (value 2 (β : ℝ)⁻¹ y) := by
  have hv := transfer 2 p y hβ he
  have hr := relative_roots p y hβ
  rw [pair_roots _ hd] at hr
  obtain ⟨h₁,h₂⟩ := pair_parts hβ ht hd
  refine ⟨hv,_,h₁,h₂,?_,?_⟩
  · rw [fderiv_normalizedDrift_eq_normalizedJacobian,hr]
  · rw [fderiv_relativeJointDrift _ _ _ hv,jointTangentJacobian_complexRoots,hr,add_assoc]
    rfl

def Family (p : Parameters H) : Prop :=
  ∃ (U : Set (Parameters H)) (B : Sensitivity)
    (b : Regularity.Continuation.Ambient H → Three),
    IsOpen U ∧ p ∈ U ∧ 0 < B ∧
    ∀ q ∈ U, ∀ β ≥ B, AnalyticAt ℝ b (data (q,(β : ℝ)⁻¹)) ∧
      let v := value 2 (β : ℝ)⁻¹ (b (data (q,(β : ℝ)⁻¹)))
      IsSVE (plant q) β v ∧ UnstablePair q β v

theorem family (p : Parameters H) (y : Three)
    (hy : assessment (plant p) 1 y = intercept 2 y)
    (ht : 0 < (plane p y).trace)
    (hd : (plane p y).trace ^ 2 < 4 * (plane p y).det) : Family p := by
  have hr := regular_of_plane p y (show (plane p y).det ≠ 0 by
    exact ne_of_gt (by linarith [sq_nonneg (plane p y).trace]))
  obtain ⟨b,hb,ha,hs⟩ := analytic_scores p 2 y hy hr
  let M := fun x : Parameters H × ℝ => plane x.1 (b (data x))
  have hm : ContinuousAt M (p,0) :=
    continuous_plane.continuousAt.comp (f := fun x : Parameters H × ℝ => (x.1,b (data x)))
      (continuous_fst.continuousAt.prodMk (ha.continuousAt.comp data_continuous.continuousAt))
  have hm0 : M (p,0) = plane p y := by simp [M,hb]
  have hc : ContinuousAt (fun x => (M x).trace) (p,0) :=
    continuous_id.matrix_trace.continuousAt.comp hm
  have hdet : ContinuousAt (fun x => (M x).det) (p,0) :=
    continuous_id.matrix_det.continuousAt.comp hm
  have htr : ∀ᶠ x in 𝓝 (p,(0:ℝ)), 2 * x.2 < (M x).trace := by
    apply (continuousAt_const.mul continuous_snd.continuousAt).eventually_lt hc
    simpa [hm0] using ht
  have hdis : ∀ᶠ x in 𝓝 (p,(0:ℝ)), (M x).trace ^ 2 < 4 * (M x).det := by
    apply (hc.pow 2).eventually_lt (continuousAt_const.mul hdet)
    simpa [hm0] using hd
  obtain ⟨V,hV,W,hW,hsub⟩ := mem_nhds_prod_iff.mp (hs.and (htr.and hdis))
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hV
  have hco : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hinv := (tendsto_inv_atTop_zero.comp hco).eventually hW
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hinv.and (eventually_gt_atTop (0 : Sensitivity)))
  refine ⟨U,B,b,ho,hp,(hB B le_rfl).2,?_⟩
  intro q hq β hβ
  obtain ⟨hw,hpos⟩ := hB β hβ
  obtain ⟨⟨hana,he⟩,ht',hd'⟩ := hsub (show (q,(β : ℝ)⁻¹) ∈ V ×ˢ W from ⟨hU hq,hw⟩)
  exact ⟨hana,unstable q _ (NNReal.coe_pos.mpr hpos) he ht' hd'⟩

end CQL.Scaled
