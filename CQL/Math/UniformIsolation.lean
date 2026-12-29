module

public import CQL.Math.HyperbolicTangents
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniform local isolation in a finite-dimensional affine chart

The estimate is uniform over all compact sets and all allowable
two-sided curves. Apply it to differences of two points to show that a
compact invariant set in a sufficiently small hyperbolic chart consists
of at most one point. No continuous splitting is used.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Polynomial Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem uniform_bound (A : Module.End ℝ E) (ha : ∀ z ∈ A.charpoly.aroots ℂ, z.re ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {K : Set E} {ε : ℝ}, IsCompact K → HasTangents A K ε → 0 ≤ ε →
      ∀ x ∈ K, ‖x‖ ≤ B * ε := by
  obtain ⟨B,hB,h⟩ := factor_estimate A _ ha
  refine ⟨B * ‖Complex.ofRealCLM‖ + 1,by positivity,?_⟩
  intro K ε hc ht he x hx
  obtain ⟨g,hg,hgx⟩ := exists_dual_vector'' ℝ x
  let L : Obs E := Complex.ofRealCLM.comp g
  have hn : ‖L‖ ≤ ‖Complex.ofRealCLM‖ :=
    (Complex.ofRealCLM.opNorm_comp_le g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)
  have heq : ‖L x‖ = ‖x‖ := by
    change ‖(g x : ℂ)‖ = _
    rw [show g x = ‖x‖ from hgx, Complex.norm_real, norm_norm]
  have hv := h hc ht he L (by rw [factors_action]; rfl) x hx
  rw [heq] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hn hB).trans (le_add_of_nonneg_right zero_le_one)) he)

def TangentOn (F : E → E) (K : Set E) : Prop :=
  ∀ x ∈ K, ∃ w : ℝ → E, w 0 = x ∧ (∀ᶠ t in 𝓝 0, w t ∈ K) ∧ HasDerivAt w (F x) 0

def CloseOn (A : Module.End ℝ E) (δ : ℝ) (F : E → E) (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y - A (x-y)‖ ≤ δ * ‖x - y‖

theorem isolation (A : Module.End ℝ E) (ha : ∀ z ∈ A.charpoly.aroots ℂ, z.re ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : Set E} {F : E → E}, IsCompact K →
      TangentOn F K → CloseOn A δ F K → K.Subsingleton := by
  obtain ⟨B,hB,h⟩ := uniform_bound A ha
  let δ := (2 * B)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro K F hc ht hp x hx y hy
  let D := (fun z : E × E => z.1 - z.2) '' (K ×ˢ K)
  have hc' : IsCompact D := (hc.prod hc).image (continuous_fst.sub continuous_snd)
  have hm : x - y ∈ D := ⟨(x,y),⟨hx,hy⟩,rfl⟩
  obtain ⟨p,hp',hmax⟩ := hc'.exists_isMaxOn ⟨_,hm⟩ continuous_norm.continuousOn
  have hd' : HasTangents A D (δ * ‖p‖) := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨a,ha0,ham,had⟩ := ht u hu
    obtain ⟨b,hb0,hbm,hbd⟩ := ht v hv
    refine ⟨fun t => a t - b t,F u - F v - A (u-v),by simp only [ha0,hb0],?_,?_,?_⟩
    · filter_upwards [ham,hbm] with t hau hbv
      exact ⟨(a t,b t),⟨hau,hbv⟩,rfl⟩
    · exact (hp u hu v hv).trans (mul_le_mul_of_nonneg_left
        (hmax (show u-v ∈ D from ⟨(u,v),⟨hu,hv⟩,rfl⟩)) hd.le)
    · change HasDerivAt _ (A (u-v) + (F u - F v - A (u-v))) _
      rw [add_sub_cancel]
      exact had.sub hbd
  have hb := h hc' hd' (mul_nonneg hd.le (norm_nonneg _)) p hp'
  rw [← mul_assoc,show B * δ = (1:ℝ)/2 by unfold δ; field_simp] at hb
  have hx' : ‖x - y‖ ≤ ‖p‖ := hmax hm
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

end CQL.Isolation
