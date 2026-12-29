module

public import CQL.Folds.CramerAnalytic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # Completing a corank-one linearization by a transverse parameter -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Module Function
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {b : E} {u : E →L[ℝ] ℝ}

def Detects (A : E →L[ℝ] E) (u : E →L[ℝ] ℝ) : Prop :=
  ∀ x, A x = 0 → u x = 0 → x = 0

theorem coordinate (hk : finrank ℝ (LinearMap.ker A.toLinearMap) ≤ 1) :
    ∃ u : E →L[ℝ] ℝ, Detects A u := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hk
  obtain ⟨u,_,hu⟩ := exists_dual_vector'' ℝ v.val
  refine ⟨u,fun x hx he => ?_⟩
  obtain ⟨c,hc⟩ := hv ⟨x,hx⟩
  have hw : c • v.val = x := congrArg Subtype.val hc
  rw [← hw,map_smul,hu,smul_eq_mul] at he
  rw [← hw]
  rcases mul_eq_zero.mp he with h|h
  · rw [h,zero_smul]
  · have h' : ‖v.val‖ = 0 := by simpa using h
    rw [norm_eq_zero.mp h',smul_zero]

theorem outside (hn : ¬ Injective A) : ∃ b, b ∉ LinearMap.range A.toLinearMap := by
  by_contra! h
  have hs : Surjective A.toLinearMap := fun x => h x
  exact hn ((LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr hs)

omit [FiniteDimensional ℝ E] in
theorem transverse (hb : b ∉ LinearMap.range A.toLinearMap)
    {x : E} {t : ℝ} (h : A x + t • b = 0) : t = 0 ∧ A x = 0 := by
  have ht : t = 0 := by
    by_contra ht
    apply hb
    refine ⟨t⁻¹ • (-x),?_⟩
    change A (t⁻¹ • (-x)) = b
    rw [map_smul,map_neg,eq_neg_of_add_eq_zero_left h,neg_neg,inv_smul_smul₀ ht]
  exact ⟨ht,by simpa only [ht,zero_smul,add_zero] using h⟩

omit [FiniteDimensional ℝ E] in
theorem augmented_injective (hu : Detects A u) (hb : b ∉ LinearMap.range A.toLinearMap)
    {L : E × ℝ →L[ℝ] E × ℝ} (hl : ∀ x, L x = (A x.1 + x.2 • b,u x.1)) :
    Injective L := by
  intro x y he
  have hz : L (x-y) = 0 := by rw [map_sub,he,sub_self]
  rw [hl] at hz
  obtain ⟨ht,ha⟩ := transverse hb (congrArg Prod.fst hz)
  exact sub_eq_zero.mp (Prod.ext (hu _ ha (congrArg Prod.snd hz)) ht)

omit [FiniteDimensional ℝ E] in
theorem perturbed_injective (hu : Detects A u) (hb : b ∉ LinearMap.range A.toLinearMap)
    {c : ℝ} (hc : c ≠ 0) {L : E →L[ℝ] E}
    (hl : ∀ x, L x = A x + (c * u x) • b) : Injective L := by
  intro x y he
  have hz : L (x-y) = 0 := by rw [map_sub,he,sub_self]
  rw [hl] at hz
  obtain ⟨ht,ha⟩ := transverse hb hz
  exact sub_eq_zero.mp (hu _ ha ((mul_eq_zero.mp ht).resolve_left hc))

end CQL.CorankOne
