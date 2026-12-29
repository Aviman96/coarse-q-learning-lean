module

public import CQL.StochasticCycle.Centered
public import CQL.Welfare.RobustComparison

/-!
# Robust simultaneous selection

All deterministic and almost-sure conclusions hold on the same
relative open region and the same closed sensitivity tail.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

theorem PhysicalSelection.selected (h : PhysicalSelection.{a,i,w} θ β) :
    SelectedOrbit.{a,i,w} θ β := by
  intro A I _ _ _ _ _ _ Ω _ D e R X P _ κ v₀ M₂ rel hs hm
  filter_upwards [h rel hs hm] with x hx
  obtain ⟨γ,T,hT,hd,hper,hn,he,_⟩ := hx.active
  exact ⟨γ,T,hT,hd,hper,hn,he.symm⟩

structure RobustCycling (θ : Θ) (β : Sensitivity) : Prop where
  unique : ∃! V, IsSVE θ.tree β V
  instability : ∀ V, IsSVE θ.tree β V → SourceInstability θ β V
  deterministic : ∀ V, IsSVE θ.tree β V → FullCycle θ β V
  stochastic : PhysicalSelection.{a,i,w} θ β

theorem uniform_cycling :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b, RobustCycling.{a,i,w} θ β := by
  obtain ⟨U,ho,hp,b,hb,hf⟩ := uniform_full_cycle
  obtain ⟨W,hw,hw₀,c,_,he⟩ := uniform_equilibrium_nonconvergence.{a,i,w}
  refine ⟨U ∩ W ∩ {θ | θ.Good},(ho.inter hw).inter Θ.isOpen_good,
    ⟨⟨hp,hw₀⟩,Θ.good_plus⟩,max b c,hb.trans_le (le_max_left _ _),?_⟩
  intro θ hθ β hβ
  have hb' := (le_max_left b c).trans hβ
  obtain ⟨_,_,hu,hs⟩ := hf θ hθ.1.1 β hb'
  refine ⟨hu,fun V hV => (hs V hV).1,fun V hV => (hs V hV).2,?_⟩
  obtain ⟨V,hV⟩ := hu.exists
  exact selection_of_avoidance (hs V hV).2 hu hθ.2 (hb.trans_le hb')
    (he θ hθ.1.2 β ((le_max_right b c).trans hβ))

theorem uniform_selected :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ b : Sensitivity, 0 < b ∧
      ∀ θ ∈ U, ∀ β ≥ b, SelectedOrbit.{a,i,w} θ β := by
  obtain ⟨U,ho,hp,b,hb,h⟩ := uniform_cycling.{a,i,w}
  exact ⟨U,ho,hp,b,hb,fun θ hθ β hβ => PhysicalSelection.selected (h θ hθ β hβ).stochastic⟩

end CQL.Cycling.Robust
