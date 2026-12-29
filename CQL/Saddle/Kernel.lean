module

public import CQL.Saddle.Outer
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The generalized kernel of a singular matrix passing the alternating test
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Blocks ι}
open Module Submodule

theorem exists_column (hd : A.det = 0) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ A *ᵥ x = 0 := by
  have h : ¬ Function.Injective A.mulVec := by
    rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,hd]
    exact not_isUnit_zero
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp h
  exact ⟨x-y,sub_ne_zero.mpr hn,by rw [mulVec_sub,hxy,sub_self]⟩

theorem Nonresonant.kill (h : Nonresonant A)
    (n : ℕ) (x : ι → ℝ) (hx : (A.toLin' ^ n) x = 0) : A *ᵥ x = 0 := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    rw [this,mulVec_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,toLin'_apply] at hx
    exact h.trivial_chain (ih _ hx) rfl

theorem Nonresonant.generalized (h : Nonresonant A)
    {x : ι → ℝ} (hx : A *ᵥ x = 0) (hn : x ≠ 0) :
    Module.End.maxGenEigenspace A.toLin' 0 = ℝ ∙ x := by
  ext y
  rw [Module.End.mem_maxGenEigenspace,mem_span_singleton,zero_smul,sub_zero]
  constructor
  · rintro ⟨n,hny⟩
    obtain ⟨c,hc⟩ := h.kernel_line hx (h.kill n y hny) hn
    exact ⟨c,hc.symm⟩
  rintro ⟨c,rfl⟩
  exact ⟨1,by rw [pow_one,toLin'_apply,mulVec_smul,hx,smul_zero]⟩

theorem Nonresonant.simple (h : Nonresonant A)
    (hd : A.det = 0) : A.toLin'.charpoly.rootMultiplicity 0 = 1 := by
  obtain ⟨x,hn,hx⟩ := exists_column hd
  rw [← LinearMap.finrank_maxGenEigenspace_eq,h.generalized hx hn,finrank_span_singleton hn]

end CQL.Saddle
