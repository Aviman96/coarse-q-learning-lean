module

public import CQL.Structure.Equilibrium
import Mathlib.Topology.Baire.BaireMeasurable

/-! # The two parameter spaces in the genericity convention -/

@[expose] public section
noncomputable section
namespace CQL.GenericSelection
open Set Filter MeasureTheory
open scoped Topology
open Folds

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

abbrev Product (H : MenuSupport S) :=
  PositiveSimplex (Menu H) × (Incidence H → ℝ)

def coordinates (a : Menu H) (p : Product H) : ParameterCoordinates H :=
  (simplexCoordinates a p.1.val,p.2)

/-- The chart can omit any one probability. The complement is taken
relative to the full product with the positive simplex. -/
theorem parameter_spaces (f : Parameters H → Prop) :
    Generically f ↔ ∃ V ∈ _root_.residual (Product H),
      (∀ a, volume (coordinates a '' Vᶜ) = 0) ∧ ∀ p ∈ V, f (table p.1 p.2) := by
  let e := parametersHomeomorphProd H
  constructor
  · rintro ⟨U,hu,hn,h⟩
    refine ⟨e.symm ⁻¹' U,?_,?_,fun _ hp => h _ hp⟩
    · change U ∈ Filter.map e.symm (_root_.residual (Product H))
      rwa [e.symm.residual_map_eq]
    intro a
    refine measure_mono_null ?_ ((parameterNull_iff a _).mp hn)
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨e.symm p,hp,rfl⟩
  rintro ⟨V,hv,hn,h⟩
  refine ⟨e ⁻¹' V,?_,?_,fun p hp => h (e p) hp⟩
  · change V ∈ Filter.map e (_root_.residual (Parameters H))
    rwa [e.residual_map_eq]
  let a := Classical.choice H.nonempty_menu
  refine (parameterNull_iff a _).mpr (measure_mono_null ?_ (hn a))
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨e p,hp,rfl⟩

/-- Each fixed-mass assertion uses its own full set. -/
theorem both (H : MenuSupport S) :
    (∃ V ∈ _root_.residual (Product H), (∀ a, volume (coordinates a '' Vᶜ) = 0) ∧
      ∀ p ∈ V, Structure.Generic ⟨H,table p.1 p.2⟩) ∧
    ∀ m : PositiveSimplex (Menu H),
      ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, Structure.Generic ⟨H,table m π⟩ :=
  ⟨(parameter_spaces _).mp (Structure.joint H),Structure.fixed_mass⟩

end CQL.GenericSelection
