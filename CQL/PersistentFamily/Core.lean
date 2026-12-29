module

public import CQL.Embedding.Transfer
public import CQL.StochasticCycle.Persistent

/-!
# Discharging both periodicity premises on a common neighborhood

The deterministic alternative is stated for arbitrary initial
conditions by failure to converge to the unique equilibrium. The
stochastic alternative uses the actual active class coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.Embedding
open Cycling Set Filter Probability MeasureTheory
open scoped Topology
universe w

theorem core_periods {θ : Robust.Θ} {β : Sensitivity} (h : Robust.RobustCycling.{0,0,w} θ β) :
    PeriodicOutside θ.tree β ∧ Robust.SelectedOrbit.{0,0,w} θ β := by
  refine ⟨?_,Robust.PhysicalSelection.selected h.stochastic⟩
  intro V hV
  obtain ⟨hn,hj⟩ := h.off_stable hV
  refine ⟨?_,hj⟩
  intro v hv hne
  obtain ⟨γ,T,hT,hd,hper,hng,he⟩ := hn v hv hne
  exact ⟨γ,T,hT,hd,hper,hng,he.symm⟩

theorem uniform_core_periods :
    ∃ U : Set Robust.Θ, IsOpen U ∧ Robust.plus ∈ U ∧ ∃ c : Sensitivity,
      ∀ θ ∈ U, ∀ β ≥ c,
        PeriodicOutside θ.tree β ∧ Robust.SelectedOrbit.{0,0,w} θ β := by
  obtain ⟨U,ho,hp,b,_,h⟩ := Robust.uniform_cycling.{0,0,w}
  exact ⟨U,ho,hp,b,fun θ hθ β hβ => core_periods (h θ hθ β hβ)⟩

/-- The extension is uniform even in the number of extra singletons and
arbitrarily small positive core mass. The tail begins before a table,
sampling space or prior has been fixed. -/
theorem uniform_persistent :
    ∃ U : Set Robust.Θ, IsOpen U ∧ Robust.plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ k : ℕ, ∀ p : Table k, core p ∈ U → ∀ β ≥ b,
        (∃! v, IsSVE (enlarged p) β v) ∧
        (∀ v, IsSVE (enlarged p) β v → BothUnstable p β v) ∧
        PeriodicOutside (enlarged p) β ∧ PeriodicSampling.{w} p β ∧ Variation.{w} p β := by
  obtain ⟨U,ho,hp,b,hb,h⟩ := uniform_variation.{w}
  obtain ⟨W,hw,hw₀,c,hh⟩ := uniform_core_periods.{w}
  refine ⟨U ∩ W,ho.inter hw,⟨hp,hw₀⟩,max b c,hb.trans_le (le_max_left _ _),?_⟩
  intro k p hc β hβ
  obtain ⟨hu,hi,hv⟩ := h k p hc.1 β ((le_max_left b c).trans hβ)
  obtain ⟨hd,hs⟩ := hh _ hc.2 β ((le_max_right b c).trans hβ)
  refine ⟨hu,hi,periodic_outside_transfer hd,?_,hv⟩
  intro Ω _ _ X P _ κ v₀ hX
  exact observed_periodic_transfer hX hs

end CQL.Embedding
