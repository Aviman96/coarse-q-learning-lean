module

public import CQL.Saddle.RootLabel
public import CQL.Equilibrium.HyperbolicDimensions

/-!
# Transport to all nearby real matrices

The upper-continuity proof for root enumerations is used at the
singular matrix itself. There is no assumption of simple nonzero
roots or of a family of continuous individual eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Polynomial
open scoped Topology ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
open Regularity.Continuation Set Matrix

theorem near_matrices (A : Matrix I I ℂ)
    (h : SimpleCenter A.charpoly.roots) (hp : (A.charpoly.roots.erase 0).prod.re ≠ 0) :
    ∀ᶠ B in 𝓝 A, NearCenter A.charpoly.roots B.charpoly.roots := by
  let V := {u : I → ℂ | NearCenter A.charpoly.roots (Finset.univ.val.map u)}
  have hall : rootEnumerations A ⊆ interior V := by
    intro u hu
    exact mem_interior_iff_mem_nhds.mpr (enumeration_near h hp hu)
  filter_upwards [(rootEnumerations_upper A).forall_isOpen _ isOpen_interior hall] with B hB
  obtain ⟨u,hu⟩ := rootEnumerations_nonempty B
  rw [show B.charpoly.roots = Finset.univ.val.map u from hu]
  exact interior_subset (hB hu)

def spectrumList (A : Blocks I) := complexCharacteristicRoots A.toLin'

theorem roots_of_real (A : Blocks I) :
    (A.map (algebraMap ℝ ℂ)).charpoly.roots = spectrumList A := by
  rw [spectrumList,complexCharacteristicRoots,charpoly_toLin',aroots_def,charpoly_map]

theorem roots_product (A : Blocks I) :
    (spectrumList A).prod = (A.det : ℂ) := by
  rw [← roots_of_real,← Matrix.det_eq_prod_roots_charpoly]
  exact (RingHom.map_det (algebraMap ℝ ℂ) A).symm

theorem near_real (A : Blocks I) (h : SimpleCenter (spectrumList A)) :
    ∀ᶠ B in 𝓝 A, NearCenter (spectrumList A) (spectrumList B) := by
  let M := fun B : Blocks I => B.map (algebraMap ℝ ℂ)
  have hc : Continuous M := Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have hh : SimpleCenter (M A).charpoly.roots := by
    unfold M
    rw [roots_of_real]
    exact h
  have hp : ((M A).charpoly.roots.erase 0).prod.re ≠ 0 := by
    change (((A.map (algebraMap ℝ ℂ)).charpoly.roots).erase 0).prod.re ≠ 0
    rw [roots_of_real]
    exact real_product A.toLin'.charpoly h
  simpa only [M,roots_of_real] using (hc.tendsto A).eventually (near_matrices (M A) hh hp)

end CQL.Saddle
