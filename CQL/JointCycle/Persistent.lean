module

public import CQL.JointCycle.Centered

/-! # The common deterministic range of the two flows in Main Theorem 7 -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem persistent_dynamics :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        (∃! V, IsSVE θ.tree β V) ∧ ∀ V, IsSVE θ.tree β V →
          SourceInstability θ β V ∧ FullCycle θ β V ∧
          (∀ v, IsNormalizedTrajectoryOn θ.tree β v (Ici 0) →
            (¬ Tendsto v atTop (𝓝 V)) →
            ∃ η : ℝ → Valuation Classes, ∃ T > (0:ℝ),
              IsNormalizedTrajectoryOn θ.tree β η univ ∧ Function.Periodic η T ∧
              (∃ t s, η t ≠ η s) ∧ realTimeLimits v = range η) ∧
          (∀ w, IsJointTrajectoryOn θ.tree β w (Ici 0) →
            (¬ Tendsto w atTop (𝓝 (V,propensity θ.tree β V))) →
            ∃ η : ℝ → Joint, ∃ T > (0:ℝ),
              IsJointTrajectoryOn θ.tree β η univ ∧ Function.Periodic η T ∧
              (∃ t s, η t ≠ η s) ∧ realTimeLimits w = range η) := by
  obtain ⟨U,ho,hp,b,hb,hall⟩ := uniform_full_cycle
  refine ⟨U,ho,hp,b,hb,?_⟩
  intro θ hθ β hβ
  obtain ⟨_,_,hu,hs⟩ := hall θ hθ β hβ
  refine ⟨hu,?_⟩
  intro V hV
  obtain ⟨hi,hc⟩ := hs V hV
  refine ⟨hi,hc,?_,fun _ => hc.planar.toSourceData.full_joint⟩
  intro v hv hn
  exact hc.normalized.periodic v hv (mt (hc.normalized.criterion v hv).mpr hn)

end CQL.Cycling.Robust
