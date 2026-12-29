module

public import CQL.Folds.GenericFolds
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The two blocks of (B.8)

December 24, lines 2948–2956. All derivatives here are taken at fixed
primitives. We differentiate the scaled valuation before imposing the zero
equation. Both blocks participate in the common left annihilator test.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds Function

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem good_rank {g : Assessment S} (hg : Good g) {x : Plane S}
    (ha : AnalyticAt ℝ g x) (hx : g x = 0) : Surjective (fderiv ℝ g x) := by
  by_cases hd : stateDet g x = 0
  · have hi := foldJacobian_ne_zero_iff.mp (hg _ hx hd)
    have hs := LinearMap.surjective_of_injective
      (f := (fderiv ℝ (foldMap g) x).toLinearMap) hi
    have he := (ha.differentiableAt.hasFDerivAt.prodMk
      (analyticAt_stateDet ha).differentiableAt.hasFDerivAt).fderiv
    intro b
    obtain ⟨z,hz⟩ := hs (b,0)
    change fderiv ℝ (fun y => (g y,stateDet g y)) x z = (b,0) at hz
    rw [he] at hz
    exact ⟨z,congrArg Prod.fst hz⟩
  · rw [stateDet,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot] at hd
    intro b
    obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hd b
    exact ⟨(z,0),hz⟩

/-- Differentiation of the real extension, including at the boundary. -/
theorem derivative (T : ReducedTree S) (v : Valuation S) (b : ℝ) (w : Valuation S) (t : ℝ) :
    fderiv ℝ (equation T) (v,b) (w,t) =
      w - fderiv ℝ (assessment T 1) (b • v) (b • w + t • v) := by
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := (v,b))).smul hasFDerivAt_fst
  have ha := (hasFDerivAt_assessment T 1 (b • v)).differentiableAt.hasFDerivAt
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (v,b))).sub
    (ha.comp (f := fun z : Plane S => z.2 • z.1) (v,b) hh)
  exact DFunLike.congr_fun hd.fderiv (w,t)

theorem state_zero (T : ReducedTree S) (v : Valuation S) :
    fderiv ℝ (fun w => equation T (w,0)) v = ContinuousLinearMap.id ℝ _ := by
  have he := (analytic_equation T (v,0)).differentiableAt.hasFDerivAt.comp
    (f := fun w => (w,0)) v (hasFDerivAt_prodMk_left v 0)
  simp only [comp_def] at he
  rw [he.fderiv]
  ext w
  change (fderiv ℝ (equation T) (v,0) (w,0)) _ = w _
  simp [derivative]

theorem rank_zero (T : ReducedTree S) (v : Valuation S) :
    Surjective (fderiv ℝ (equation T) (v,0)) :=
  fun w => ⟨(w,0),by simp [derivative]⟩

private theorem basis_expansion (v : Valuation S) :
    v = ∑ j, v j • (Pi.single j 1 : Valuation S) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext i
  by_cases h : i = j <;> simp [h]

private def dual (a : Valuation S) : Valuation S →ₗ[ℝ] ℝ :=
  ∑ i, a i • LinearMap.proj i

omit [DecidableEq S] in
private theorem dual_apply (a z : Valuation S) : dual a z = ∑ i, a i * z i := by
  simp [dual,LinearMap.sum_apply]

private theorem dual_representation (φ : Valuation S →ₗ[ℝ] ℝ) (z : Valuation S) :
    (∑ i, φ (Pi.single i 1) * z i) = φ z := by
  conv_rhs => rw [basis_expansion z]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

/-- A nonzero left annihilator is witnessed by its pairing with a vector
being one. No choice of a nonzero coordinate or sign is needed. -/
theorem rank_failure_iff (D : Plane S →L[ℝ] Valuation S) :
    ¬ Surjective D ↔ ∃ a z : Valuation S, (∑ i, a i * z i) = 1 ∧
      (∀ j, (∑ i, a i * D (Pi.single j 1,0) i) = 0) ∧
      (∑ i, a i * D (0,1) i) = 0 := by
  constructor
  · intro hn
    have hr : (LinearMap.range D.toLinearMap).dualAnnihilator ≠ ⊥ := by
      rw [Ne,Submodule.dualAnnihilator_eq_bot_iff,LinearMap.range_eq_top]
      exact hn
    obtain ⟨φ,hφ,hne⟩ := Submodule.ne_bot_iff _ |>.mp hr
    have he (y : Plane S) : φ (D y) = 0 :=
      (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨y,rfl⟩
    obtain ⟨w,hw⟩ : ∃ w, φ w ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext h)
    refine ⟨fun i => φ (Pi.single i 1),(φ w)⁻¹ • w,?_,fun j => ?_,?_⟩
    · rw [dual_representation,map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
    · rw [dual_representation,he]
    · rw [dual_representation,he]
  · rintro ⟨a,z,hz,hv,hb⟩ hs
    let L := (dual a).comp D.toLinearMap
    have hl (j : S) : L (Pi.single j 1,0) = 0 := (dual_apply _ _).trans (hv j)
    have ht : L (0,1) = 0 := (dual_apply _ _).trans hb
    obtain ⟨⟨w,t⟩,hw⟩ := hs z
    have h₁ : L (w,t) = 1 := by
      change dual a (D (w,t)) = 1
      rw [hw,dual_apply,hz]
    have h₂ : L (w,t) = 0 := by
      have he : (w,t) = LinearMap.inl ℝ (Valuation S) ℝ w + t • (0,1) := by
        ext <;> simp
      rw [he,map_add,map_smul,ht,basis_expansion w,map_sum,map_sum]
      simp only [map_smul,LinearMap.inl_apply,hl,smul_zero,Finset.sum_const_zero,add_zero]
    exact one_ne_zero (h₁.symm.trans h₂)

def stateEntry (b : ℝ) (B : S → S → ℝ) (i j : S) : ℝ :=
  (Pi.single j 1 : Valuation S) i - b * B i j

def sensitivityEntry (v : Valuation S) (B : S → S → ℝ) (i : S) : ℝ :=
  0 - ∑ j, v j * B i j

def scaledEntry (T : ReducedTree S) (v : Valuation S) (b : ℝ) (i j : S) : ℝ :=
  fderiv ℝ (assessment T 1) (b • v) (Pi.single j 1) i

theorem state_entry (T : ReducedTree S) (v : Valuation S) (b : ℝ) (i j : S) :
    fderiv ℝ (equation T) (v,b) (Pi.single j 1,0) i =
      stateEntry b (scaledEntry T v b) i j := by
  simp [derivative,scaledEntry,stateEntry]

theorem sensitivity_entry (T : ReducedTree S) (v : Valuation S) (b : ℝ) (i : S) :
    fderiv ℝ (equation T) (v,b) (0,1) i =
      sensitivityEntry v (scaledEntry T v b) i := by
  rw [derivative,smul_zero,one_smul,zero_add,Pi.sub_apply]
  have he (L : Valuation S →L[ℝ] Valuation S) :
      L v i = ∑ j, v j * L (Pi.single j 1) i := by
    conv_lhs => rw [basis_expansion v]
    simp [map_sum,Finset.sum_apply]
  rw [he]
  rfl

end CQL.RegularParameters
