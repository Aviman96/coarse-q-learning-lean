module

public import CQL.Dynamics.BalancedMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Linarith

/-!
# Real parts of the normalized and joint spectra

December 24, Appendix I, physical p. 149, lines 9469–9477. Multiplying
a real skew matrix by i yields a complex Hermitian matrix. The full
multiset of joint roots uses the relative simplex tangent.
-/

@[expose] public section
noncomputable section
namespace CQL.Balanced

open Matrix Polynomial

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every characteristic root of a real skew matrix minus the identity
has real part minus one. -/
theorem shifted_skew_real {M : Matrix S S ℝ} (hM : ∀ i j, M j i = -M i j) {z : ℂ}
    (hz : z ∈ (M - 1).charpoly.aroots ℂ) : z.re = -1 := by
  let N := M.map (algebraMap ℝ ℂ)
  have herm : (Complex.I • N).IsHermitian := by
    change (Complex.I • N)ᴴ = _
    ext i j : 1
    simp [N,hM i j]
  have shift : (M - 1).charpoly = M.charpoly.comp (X + 1) := by
    simpa using charpoly_sub_scalar M 1
  have he := (mem_aroots.mp hz).2
  rw [shift,aeval_comp,map_add,aeval_X,map_one,aeval_def,eval₂_eq_eval_map,← charpoly_map] at he
  have hN : z+1 ∈ spectrum ℂ N := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr he
  have hi : Complex.I * (z+1) ∈ spectrum ℂ (Complex.I • N) :=
    (spectrum.smul_mem_smul_iff (r := Units.mk0 _ Complex.I_ne_zero)).mpr hN
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,IsRoot.def,herm.charpoly_eq,eval_prod,
    Finset.prod_eq_zero_iff] at hi
  obtain ⟨i,_,hi⟩ := hi
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  have hre := congrArg Complex.im hi
  simp at hre
  linarith

variable {T : ReducedTree S} {c : ℝ}

/-- The shift by the identity preserves the diagonal conjugation. -/
theorem charpoly (h : Balanced T c) (β : Sensitivity) :
    (normalizedJacobian T β (fun _ => c)).charpoly =
      ((-(β : ℝ) / 2) • skewMatrix T c - 1).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ S),LinearMap.toMatrix_eq_toMatrix',
    h.normalized_matrix]
  obtain ⟨hd,hs,_⟩ := h.similarity
  symm
  apply Matrix.charpoly_eq_of_mul_eq_mul hd
  rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hs]

theorem normalized_real (h : Balanced T c) (β : Sensitivity) :
    ∀ z ∈ complexCharacteristicRoots (normalizedJacobian T β (fun _ => c)), z.re = -1 := by
  intro z hz
  rw [complexCharacteristicRoots,h.charpoly] at hz
  apply shifted_skew_real _ hz
  intro i j
  rw [Matrix.smul_apply,Matrix.smul_apply,h.similarity.2.2 i j,smul_neg]

/-- Multiplicities include all the additional frequency directions,
including coincident roots at minus one. -/
theorem joint_spectrum (h : Balanced T c) (β : Sensitivity) :
    let p : Valuation S := fun _ => c
    let j := complexCharacteristicRoots (jointTangentJacobian T β p)
    j = complexCharacteristicRoots (normalizedJacobian T β p) +
      Multiset.replicate (Fintype.card S - 1) (-1) ∧ ∀ z ∈ j, z.re = -1 := by
  refine ⟨jointTangentJacobian_complexRoots T β _,fun z hz => ?_⟩
  rw [jointTangentJacobian_complexRoots] at hz
  rcases Multiset.mem_add.mp hz with he | he
  · exact h.normalized_real β _ he
  · rw [Multiset.eq_of_mem_replicate he]
    simp

end CQL.Balanced
