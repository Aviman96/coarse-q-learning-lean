module

public import CQL.Math.RegularCharts
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simultaneous persistence on any finite sample

Apply the local inverse theorem to the map retaining the perturbation
parameter. There is no global compactness or nonsingularity premise.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Set Filter Function
open scoped ContDiff Topology

variable {ι J : Type*} [Fintype ι] {F G : Space ι → Space ι}

/-- A bound on every finite sample of distinct regular zeros. -/
def Bound (F : Space ι → Space ι) (N : ℕ) : Prop :=
  ∀ s : Finset (Space ι), (∀ x ∈ s, F x = 0 ∧ jac F x ≠ 0) → s.card ≤ N

theorem Bound.le_card {N : ℕ} (h : Bound F N) [Fintype J] {x : J → Space ι}
    (hi : Injective x) (hz : ∀ j, F (x j) = 0 ∧ jac F (x j) ≠ 0) : Fintype.card J ≤ N := by
  classical
  have hh := h (Finset.univ.image x) fun _ hx => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hz j
  rwa [Finset.card_image_of_injective _ hi, Finset.card_univ] at hh

theorem jac_iff (F : Space ι → Space ι) (x : Space ι) :
    jac F x ≠ 0 ↔ Injective (fderiv ℝ F x) := by
  change LinearMap.det (fderiv ℝ F x).toLinearMap ≠ 0 ↔
    Injective (fderiv ℝ F x).toLinearMap
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]

theorem local_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → E} {x : E} (h : ContDiff ℝ ∞ H)
    (hi : Injective (fderiv ℝ H x)) {U : Set E} (hU : U ∈ 𝓝 x) : H '' U ∈ 𝓝 (H x) := by
  let L := (fderiv ℝ H x).toLinearMap
  have inj : Injective L := hi
  let e := (LinearEquiv.ofBijective L
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt H (e : E →L[ℝ] E) x := h.hasStrictFDerivAt (by simp)
  have hm := hd.mem_toOpenPartialHomeomorph_source
  exact hd.toOpenPartialHomeomorph.image_mem_nhds hm hU

def deform (F G : Space ι → Space ι) (z : ℝ × Space ι) :=
  (z.1, F z.2 - z.1 • G z.2)

theorem deform_smooth (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (deform F G) :=
  contDiff_fst.prodMk ((hF.comp contDiff_snd).sub (contDiff_fst.smul (hG.comp contDiff_snd)))

theorem deform_regular (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) {x : Space ι}
    (hr : jac F x ≠ 0) : Injective (fderiv ℝ (deform F G) (0,x)) := by
  let z : ℝ × Space ι := (0,x)
  have ha : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ (Space ι)) z := hasFDerivAt_fst
  have hb : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ (Space ι)) z := hasFDerivAt_snd
  have hd := ha.prodMk ((((hF.differentiable (by simp) x).hasFDerivAt).comp z hb).sub
    (ha.smul (((hG.differentiable (by simp) x).hasFDerivAt).comp z hb)))
  have he (v : ℝ × Space ι) :
      fderiv ℝ (deform F G) (0,x) v = (v.1, fderiv ℝ F x v.2 - v.1 • G x) := by
    rw [show fderiv ℝ (deform F G) (0,x) = _ from hd.fderiv]
    simp [ContinuousLinearMap.prod_apply, z]
  intro v w h
  rw [he, he, Prod.mk.injEq] at h
  refine Prod.ext h.1 ((jac_iff F x).mp hr ?_)
  have heq := h.2
  rw [h.1] at heq
  exact sub_left_inj.mp heq

theorem persist (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (s : Finset (Space ι)) (h : ∀ x ∈ s, F x = 0 ∧ jac F x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y : ↥s → Space ι, Injective y ∧
      ∀ j, F (y j) = t • G (y j) := by
  classical
  obtain ⟨U,hu,hd⟩ := s.finite_toSet.t2_separation
  have hh (j : ↥s) :
      ∀ᶠ t : ℝ in 𝓝 0, ∃ y ∈ U j.val, F y = t • G y := by
    have hz := h _ j.property
    have hs : Prod.snd ⁻¹' U j.val ∈ 𝓝 ((0:ℝ),j.val) :=
      continuous_snd.continuousAt.preimage_mem_nhds ((hu j).2.mem_nhds (hu j).1)
    have ht := local_image (deform_smooth hF hG) (deform_regular hF hG hz.2) hs
    have he : deform F G (0,j) = (0,0) := by simp [deform, hz.1]
    rw [he] at ht
    have hc : Continuous (fun t : ℝ => (t,(0 : Space ι))) := continuous_id.prodMk continuous_const
    have hi : ∀ᶠ t : ℝ in 𝓝 0, (t,(0 : Space ι)) ∈ deform F G '' (Prod.snd ⁻¹' U j.val) :=
      hc.continuousAt.eventually ht
    filter_upwards [hi] with t ht
    obtain ⟨⟨a,y⟩,hy,e⟩ := ht
    change (a, F y - a • G y) = (t,0) at e
    obtain ⟨rfl,h0⟩ := Prod.mk.inj e
    exact ⟨y,hy,sub_eq_zero.mp h0⟩
  filter_upwards [eventually_all.mpr hh] with t ht
  choose y hy he using ht
  refine ⟨y,?_,he⟩
  intro j k h'
  by_contra hn
  exact Set.disjoint_left.mp (hd j.property k.property (fun e => hn (Subtype.ext e)))
    (hy j) (h'.symm ▸ hy k)

end CQL.Projection
