module

public import CQL.JointCycle.Persistent
public import CQL.Dynamics.JointEulerTracking
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Lipschitz comparison at the same frequencies

For any compact set of admissible sufficient statistics, the corresponding
points on the plane form another compact set, with the same denominators.
No lower bound uniform in initial valuations or sensitivity is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
open scoped ContDiff

theorem smooth_shares (β : Sensitivity) : ContDiff ℝ ∞ (shares β) := by
  have hc : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le (by simp)
  unfold shares
  exact ContDiff.prodMk (hc.comp (f := fun v : Valuation Classes => (β:ℝ)*(v 0-v 1))
    (by fun_prop)) (hc.comp (f := fun v : Valuation Classes => (β:ℝ)*(v 2-v 1)) (by fun_prop))

namespace Θ
variable (θ)

theorem plane_read_mem (hw : w ∈ sufficientStateDomain Classes) :
    θ.plane (θ.readPlane w) ∈ sufficientStateDomain Classes := by
  have hd := (sufficientToJoint_mem_iff w).mpr hw
  apply (θ.plane_admissible _).mpr
  rw [readPlane,θ.freq_project hd]
  exact hd.2.1

theorem share_error (β : Sensitivity) (hk : IsCompact K) (hd : K ⊆ sufficientStateDomain Classes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ‖shares β (sufficientToJoint z).1 - shares β (θ.values (θ.readPlane z))‖ ≤
        C * ‖θ.errors z‖ := by
  let f := fun z : Joint => shares β (sufficientToJoint z).1
  let A := positiveFrequencyDomain Classes ×ˢ (univ : Set (Valuation Classes))
  have hs : ContDiffOn ℝ ∞ f A :=
    ((smooth_shares β).comp contDiff_fst).comp_contDiffOn contDiffOn_sufficientToJoint
  have hu := hk.union (hk.image (θ.plane_continuous.comp θ.read_continuous))
  have ha : sufficientStateDomain Classes ⊆ A :=
    fun _ hz => ⟨mem_positiveFrequencyDomain.mpr hz.1.1,trivial⟩
  have hsub : K ∪ (θ.plane ∘ θ.readPlane) '' K ⊆ A := by
    rintro _ (hz|⟨z,hz,rfl⟩)
    · exact ha (hd hz)
    · exact ha (θ.plane_read_mem (hd hz))
  obtain ⟨L,hL⟩ := lipschitz_on_compact_in_open
    ((isOpen_positiveFrequencyDomain Classes).prod isOpen_univ) hs hu hsub
  refine ⟨L,L.coe_nonneg,?_⟩
  intro z hz
  have h := hL.dist_le_mul z (Or.inl hz) (θ.plane (θ.readPlane z))
    (Or.inr (mem_image_of_mem (θ.plane ∘ θ.readPlane) hz))
  have hv : θ.values (θ.readPlane z) = (sufficientToJoint (θ.plane (θ.readPlane z))).1 :=
    θ.values_eq_of_freq_pos ((θ.plane_admissible _).mp (θ.plane_read_mem (hd hz)))
  rw [hv]
  have hn : ‖((0:Valuation Classes),θ.errors z)‖ = ‖θ.errors z‖ := by
    rw [Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
  rw [dist_eq_norm,dist_eq_norm,readPlane,θ.plane_difference (hd hz),hn] at h
  exact h

end Θ
end CQL.Cycling.Robust
