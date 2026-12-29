module

public import CQL.PlaneCycle.Affine
public import CQL.Quotient.Periodic

/-!
# Exact and robust parameter ranges

The normalized classification and the invariant-plane classification
can be asserted on the very same neighborhood and threshold. Neither
conclusion uses an assumption about the behavior of nearby off-plane
asynchronous trajectories.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ} {w γ : ℝ → Joint}

/-- The reduced ODE and its invariant-plane realization. -/
structure PlanarCycle (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop
    extends SourceData θ β V where
  planar : ∀ p, IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0) →
    (∀ s, 0 < θ.freq (p 0) s) → p 0 ≠ shares β V → PlanarOrbit θ β p
  sufficient : ∀ w, IsSufficientTrajectoryOn θ.tree β w (Ici 0) →
    w 0 ∈ range θ.plane → w 0 ≠ θ.plane (shares β V) → SufficientOrbit θ β w

theorem SourceData.planar_cycle (h : SourceData θ β V) : PlanarCycle θ β V :=
  ⟨h,fun _ => h.reduced,fun _ => h.affine⟩

theorem uniform_planar_cycle :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        θ.w < θ.v ∧ θ.t < θ.z ∧ (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V →
          SourceInstability θ β V ∧ NormalizedCycle θ β V ∧ PlanarCycle θ β V := by
  obtain ⟨U,ho,hp,b,hb,hall⟩ := uniform_normalized_cycle
  refine ⟨U,ho,hp,b,hb,?_⟩
  intro θ hθ β hβ
  obtain ⟨hw,ht,hu,hs⟩ := hall θ hθ β hβ
  refine ⟨hw,ht,hu,?_⟩
  intro V hV
  obtain ⟨hi,hn⟩ := hs V hV
  exact ⟨hi,hn,SourceData.planar_cycle
    ⟨hV,fun _ hW => hu.unique hW hV,fun z hz => (hi.planar_source z hz).1⟩⟩

theorem centered_planar_cycle (β : Sensitivity) (hb : (8 : ℝ) < β) :
    (∀ V, IsSVE baseTree β V ↔ V = 0) ∧ NormalizedCycle centeredTable β 0 ∧
      PlanarCycle centeredTable β 0 := by
  obtain ⟨hu,hn⟩ := centered_normalized_cycle β hb
  refine ⟨hu,hn,SourceData.planar_cycle ⟨hn.equilibrium,fun W => (hu W).mp,?_⟩⟩
  rw [← centeredTable.gap_roots hn.equilibrium]
  exact hn.positive

end CQL.Cycling.Robust
