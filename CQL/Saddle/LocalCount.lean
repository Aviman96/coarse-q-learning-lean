module

public import CQL.Saddle.CenterCount
public import CQL.Saddle.SaddleNode

/-!
# Local orientation and unstable dimensions

At a simple center, use one sign factor for all nearby valuation
and sensitivity pairs. Include both Jacobians on their actual spaces.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
variable {β : Sensitivity} {v : Valuation S}

def linearization (T : ReducedTree S) (p : Valuation S × Sensitivity) : Blocks S :=
  - stateMatrix (equation T) (p.1,(p.2:ℝ))

theorem linearization_continuous (T : ReducedTree S) : Continuous (linearization T) := by
  have hc : Continuous (stateMatrix (equation T)) := by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun x => ?_
    let L : Valuation S →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let M := ContinuousLinearMap.apply ℝ (Valuation S) ((Pi.single j 1, 0) : Plane S)
    exact ((L.analyticAt _).comp ((M.analyticAt _).comp (analytic_equation T x).fderiv)).continuousAt
  exact (hc.comp (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))).neg

theorem linearization_det (T : ReducedTree S) (b : Sensitivity) (u : Valuation S) :
    (linearization T (u,b)).det = (-1:ℝ)^Fintype.card S * orientationDet T b u := by
  rw [linearization,Matrix.det_neg,state_matrix_det,determinant_eq]

theorem linearization_roots (T : ReducedTree S) (b : Sensitivity) (u : Valuation S) :
    spectrumList (linearization T (u,b)) = complexCharacteristicRoots (normalizedJacobian T b u) := by
  rw [spectrumList,linearization,valuation_matrix]

def HasCount (T : ReducedTree S) (b : Sensitivity) (w : Valuation S) (k : ℕ) : Prop :=
  HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T b w)) ∧
  HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T b w)) ∧
  unstableRootCount (complexCharacteristicRoots (normalizedJacobian T b w)) = k ∧
  unstableRootCount (complexCharacteristicRoots (jointTangentJacobian T b w)) = k

theorem local_count
    (h : SimpleCenter (complexCharacteristicRoots (normalizedJacobian T β v))) :
    ∃ (c : ℝ) (k : ℕ), c ≠ 0 ∧ ∀ᶠ p : Valuation S × Sensitivity in 𝓝 (v,β),
      orientationDet T p.2 p.1 ≠ 0 → HasCount T p.2 p.1
        (k + if 0 < c * orientationDet T p.2 p.1 then 1 else 0) := by
  let A := linearization T (v,β)
  have hc : SimpleCenter (spectrumList A) := by unfold A; rw [linearization_roots]; exact h
  let a := ((spectrumList A).erase 0).prod.re
  have he : a ≠ 0 := real_product A.toLin'.charpoly hc
  have hn : (-1:ℝ)^Fintype.card S ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨(-1:ℝ)^Fintype.card S * a,unstableRootCount (spectrumList A),mul_ne_zero hn he,?_⟩
  filter_upwards [((linearization_continuous T).tendsto (v,β)).eventually
    (center_counts A hc)] with p hp
  rcases p with ⟨u,b⟩
  intro hd
  rw [linearization_det,linearization_roots] at hp
  obtain ⟨hh,hk⟩ := hp (mul_ne_zero hn hd)
  obtain ⟨hh',hk'⟩ := jointTangentJacobian_hyperbolicity_and_unstable_count T b u
  rw [mul_right_comm] at hk
  exact ⟨hh,hh'.mp hh,hk,hk'.symm.trans hk⟩

end CQL.Saddle
