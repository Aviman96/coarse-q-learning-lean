module

public import CQL.ProjectedCycles.Lipschitz
public import CQL.ProjectedCycles.Dynamics
import Mathlib.Tactic.Abel

/-!
# Exponential forcing at every deterministic time

Use the full physical denominators. A single bound works along the
entire forward path, including any transient outside the open square.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
namespace Θ
variable (θ)

def forcing (β : Sensitivity) (z : Joint) : ℝ × ℝ :=
  shares β (sufficientToJoint z).1 - shares β (θ.values (θ.readPlane z))

theorem forced_filter (hz : IsSufficientTrajectoryOn θ.tree β Z (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (θ.readPlane ∘ Z)
      (θ.field β (θ.readPlane (Z t)) + θ.forcing β (Z t)) (Ici 0) t := by
  have he : θ.field β (θ.readPlane (Z t)) + θ.forcing β (Z t) =
      shares β (sufficientToJoint (Z t)).1 - θ.readPlane (Z t) := by
    unfold field forcing
    abel
  rw [he]
  exact θ.project_derivWithin hz.toJoint ht

theorem sufficient_compact (hz : IsSufficientTrajectoryOn θ.tree β Z (Ici 0)) :
    ∃ L, IsCompact L ∧ L ⊆ sufficientStateDomain Classes ∧ MapsTo Z (Ici 0) L := by
  obtain ⟨L,hk,hd,hm⟩ := hz.toJoint.compact_containment
  refine ⟨jointToSufficient '' L,hk.image contDiff_jointToSufficient.continuous,
    image_subset_iff.mpr (fun _ hx => (jointToSufficient_mem_iff _).mpr (hd hx)),?_⟩
  intro t ht
  exact ⟨_,hm ht,jointToSufficient_sufficientToJoint
    (mem_positiveFrequencyDomain.mpr (hz.1 ht).1.1)⟩

theorem forced_exponential (hz : IsSufficientTrajectoryOn θ.tree β Z (Ici 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0:ℝ),
      ‖θ.forcing β (Z t)‖ ≤ C * ‖θ.errors (Z t)‖ ∧
      C * ‖θ.errors (Z t)‖ = C * ‖θ.errors (Z 0)‖ * Real.exp (-t) := by
  obtain ⟨L,hk,hd,hm⟩ := θ.sufficient_compact hz
  obtain ⟨C,hC,h⟩ := θ.share_error β hk hd
  refine ⟨C,hC,fun t ht => ⟨h _ (hm ht),?_⟩⟩
  have he : θ.errors (Z t) = Real.exp (-t) • θ.errors (Z 0) :=
    funext (θ.errors_exp hz ht)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm (Real.exp _),mul_assoc]

theorem deterministic_filter (hz : IsSufficientTrajectoryOn θ.tree β Z (Ici 0)) :
    (∃ L, IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, θ.readPlane (Z t) ∈ L) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0:ℝ), ‖θ.forcing β (Z t)‖ ≤ B * Real.exp (-t)) ∧
    TracksAllWindows (θ.reducedFlow β) (θ.readPlane ∘ Z) := by
  obtain ⟨C,hC,h⟩ := θ.forced_exponential hz
  exact ⟨θ.sufficient_trapped hz,⟨_,mul_nonneg hC (norm_nonneg (θ.errors (Z 0))),
    fun t ht => (h t ht).1.trans_eq (h t ht).2⟩,(statistic_tracking hz).1⟩

end Θ
end CQL.Cycling.Robust
