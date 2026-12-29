module

public import CQL.Equilibrium.ContinuationCover
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Data.Multiset.Fintype

/-!
# Compactness of enumerations of characteristic roots

For the local dimension step in December C.2–C.3, lines 3676–3678 and
3719–3720. The order of the roots of a complex matrix can be arbitrary.
Their algebraic multiplicities must be retained, even at defective matrices.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity.Continuation
open Filter Set Polynomial
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Every ordering of the complex roots, including their repetitions. -/
def rootEnumerations (A : Matrix I I ℂ) : Set (I → ℂ) :=
  {u | A.charpoly.roots = Finset.univ.val.map u}

theorem rootEnumerations_nonempty (A : Matrix I I ℂ) :
    (rootEnumerations A).Nonempty := by
  classical
  let m := A.charpoly.roots
  have hc : Fintype.card I = Fintype.card m := by
    rw [Multiset.card_coe, IsAlgClosed.card_roots_eq_natDegree, A.charpoly_natDegree_eq_dim]
  let e : I ≃ m := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i : ℂ),?_⟩
  have h := Multiset.map_univ_coe m
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map] at h
  exact h.symm

/-- Equality of the determinants and the full products at every complex argument
detects the multiset. The reverse implication uses the roots of a polynomial
product, including any repeated factors. -/
theorem mem_rootEnumerations_iff (A : Matrix I I ℂ) (u : I → ℂ) :
    u ∈ rootEnumerations A ↔
      ∀ z : ℂ, (Matrix.scalar I z - A).det = ∏ i, (z - u i) := by
  change A.charpoly.roots = Finset.univ.val.map u ↔ _
  constructor
  · intro h z
    rw [← Matrix.eval_charpoly,
      (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic A.charpoly_monic,
      h, Multiset.map_map, Finset.prod_map_val]
    rfl
  · intro h
    have hp : A.charpoly = ((Finset.univ.val.map u).map (fun a => X - C a)).prod := by
      apply Polynomial.funext
      intro z
      rw [Matrix.eval_charpoly, h, eval_multiset_prod, Multiset.map_map, Multiset.map_map,
        Finset.prod_map_val]
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    rw [hp, roots_multiset_prod_X_sub_C]

theorem rootEnumerations_closed :
    IsClosed {p : Matrix I I ℂ × (I → ℂ) | p.2 ∈ rootEnumerations p.1} := by
  simp_rw [mem_rootEnumerations_iff, ofPred_forall]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact (continuous_const.sub continuous_fst).matrix_det
  · exact continuous_finsetProd _ fun i _ =>
      continuous_const.sub ((continuous_apply i).comp continuous_snd)

open scoped Matrix.Norms.Operator in
/-- Each enumeration is bounded locally by the matrix norm times the norm
of the identity. This also covers a matrix indexed by the empty type. -/
theorem rootEnumerations_upper (A : Matrix I I ℂ) :
    UpperHemicontinuousAt rootEnumerations A := by
  let R := (‖A‖ + 1) * ‖(1 : Matrix I I ℂ)‖
  let K := {u : I → ℂ | ∀ i, u i ∈ Metric.closedBall 0 R}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply upper_of_closed hk _ rootEnumerations_closed
  have hnear : ∀ᶠ B in 𝓝 A, ‖B‖ < ‖A‖ + 1 :=
    continuous_norm.continuousAt.eventually (eventually_lt_nhds (lt_add_one _))
  filter_upwards [hnear] with B hB
  intro u hu i
  have hmem : u i ∈ B.charpoly.roots := by
    rw [show B.charpoly.roots = Finset.univ.val.map u from hu]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hs : u i ∈ spectrum ℂ B :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((mem_roots B.charpoly_monic.ne_zero).mp hmem)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (spectrum.norm_le_norm_mul_of_mem hs).trans
    (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))

end CQL.Regularity.Continuation
