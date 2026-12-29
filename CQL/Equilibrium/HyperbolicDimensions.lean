module

public import CQL.Equilibrium.RootEnumeration
public import CQL.Dynamics.LocalSpectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local constancy of the stable and unstable dimensions

December C.2–C.3, lines 3676–3678 and 3719–3720. The dimensions are the
numbers of complex characteristic roots in the two open half-planes, with
algebraic multiplicity. We permit arbitrary nonsymmetric perturbations.
-/

@[expose] public section
noncomputable section

namespace CQL
open Filter Set
open scoped Topology

/-- Stable directions counted with algebraic multiplicity. -/
def stableRootCount (roots : Multiset ℂ) : ℕ :=
  (roots.filter (fun z => z.re < 0)).card

/-- The extra frequency directions on the simplex tangent are all stable. -/
theorem jointTangentJacobian_stable_count {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    stableRootCount (complexCharacteristicRoots (jointTangentJacobian T β v)) =
      stableRootCount (complexCharacteristicRoots (normalizedJacobian T β v)) +
        (Fintype.card S - 1) := by
  have he : (Multiset.replicate (Fintype.card S - 1) (-1 : ℂ)).filter (fun z => z.re < 0) =
      Multiset.replicate (Fintype.card S - 1) (-1 : ℂ) := by
    apply Multiset.filter_eq_self.mpr
    intro z hz
    rw [Multiset.eq_of_mem_replicate hz]
    norm_num
  rw [jointTangentJacobian_complexRoots, stableRootCount, Multiset.filter_add, he,
    Multiset.card_add, Multiset.card_replicate, stableRootCount]

namespace Regularity.Continuation

/-- In a neighborhood of a hyperbolic enumeration every coordinate stays
in the same open half-plane. -/
private theorem tuple_dimensions {I : Type*} [Fintype I] (u : I → ℂ)
    (hh : HyperbolicSpectrum (Finset.univ.val.map u)) :
    ∀ᶠ v in 𝓝 u, HyperbolicSpectrum (Finset.univ.val.map v) ∧
      stableRootCount (Finset.univ.val.map v) = stableRootCount (Finset.univ.val.map u) ∧
      unstableRootCount (Finset.univ.val.map v) = unstableRootCount (Finset.univ.val.map u) := by
  have hs (i : I) : ∀ᶠ v in 𝓝 u, (v i).re ≠ 0 ∧
      ((v i).re < 0 ↔ (u i).re < 0) ∧ (0 < (v i).re ↔ 0 < (u i).re) := by
    have hc : Continuous (fun v : I → ℂ => (v i).re) :=
      Complex.continuous_re.comp (continuous_apply i)
    have hne := hh (u i) (Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [(hc.tendsto u).eventually (eventually_lt_nhds h)] with v hv
      exact ⟨hv.ne,iff_of_true hv h,iff_of_false hv.not_gt h.not_gt⟩
    · filter_upwards [(hc.tendsto u).eventually (eventually_gt_nhds h)] with v hv
      exact ⟨hv.ne',iff_of_false hv.not_gt h.not_gt,iff_of_true hv h⟩
  filter_upwards [eventually_all.mpr hs] with v hv
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact (hv i).1
  · simp only [stableRootCount, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ => (hv i).2.1)
  · simp only [unstableRootCount, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ => (hv i).2.2)

/-- A single matrix neighborhood preserves both half-plane counts and
excludes every root on the imaginary axis. -/
theorem matrix_dimensions {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hh : HyperbolicSpectrum A.charpoly.roots) :
    ∀ᶠ B in 𝓝 A, HyperbolicSpectrum B.charpoly.roots ∧
      stableRootCount B.charpoly.roots = stableRootCount A.charpoly.roots ∧
      unstableRootCount B.charpoly.roots = unstableRootCount A.charpoly.roots := by
  let V := {u : I → ℂ | HyperbolicSpectrum (Finset.univ.val.map u) ∧
    stableRootCount (Finset.univ.val.map u) = stableRootCount A.charpoly.roots ∧
    unstableRootCount (Finset.univ.val.map u) = unstableRootCount A.charpoly.roots}
  have hall : rootEnumerations A ⊆ interior V := by
    intro u hu
    apply mem_interior_iff_mem_nhds.mpr
    change A.charpoly.roots = Finset.univ.val.map u at hu
    unfold V
    rw [hu]
    exact tuple_dimensions u (hu ▸ hh)
  filter_upwards [(rootEnumerations_upper A).forall_isOpen _ isOpen_interior hall] with B hB
  obtain ⟨u,hu⟩ := rootEnumerations_nonempty B
  rw [show B.charpoly.roots = Finset.univ.val.map u from hu]
  exact interior_subset (hB hu)

/-- The real finite-dimensional version in the operator norm. A basis is
used only to transfer the result for complex matrices. -/
theorem operator_dimensions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots L.toLinearMap)) :
    ∀ᶠ M in 𝓝 L, HyperbolicSpectrum (complexCharacteristicRoots M.toLinearMap) ∧
      stableRootCount (complexCharacteristicRoots M.toLinearMap) =
        stableRootCount (complexCharacteristicRoots L.toLinearMap) ∧
      unstableRootCount (complexCharacteristicRoots M.toLinearMap) =
        unstableRootCount (complexCharacteristicRoots L.toLinearMap) := by
  let b := Module.finBasis ℝ E
  let F (M : E →L[ℝ] E) := (LinearMap.toMatrix b b M.toLinearMap).map (algebraMap ℝ ℂ)
  have hc : Continuous F := by
    apply Continuous.matrix_map _ Complex.continuous_ofReal
    exact ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have hr (M) : (F M).charpoly.roots = complexCharacteristicRoots M.toLinearMap := by
    simp only [F, Matrix.charpoly_map, LinearMap.charpoly_toMatrix, complexCharacteristicRoots,
      Polynomial.aroots_def]
  have hL : HyperbolicSpectrum (F L).charpoly.roots := by rw [hr]; exact hh
  simpa only [hr] using (hc.tendsto L).eventually (matrix_dimensions (F L) hL)

end Regularity.Continuation
end CQL
