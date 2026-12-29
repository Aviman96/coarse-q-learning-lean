module

public import CQL.ValuationLimits.Continuum
public import CQL.ValuationLimits.Branches
public import CQL.ValuationLimits.Persistence
public import CQL.Structure.Generic
import Mathlib.MeasureTheory.Measure.Prod

/-! # The finite limit contrast at generic primitives -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open CyclicTriangle Set MeasureTheory

theorem dense_of_conull {S : Type*} [Fintype S] [DecidableEq S]
    {H : MenuSupport S} {A : Set (Parameters H)} (h : ParameterNull Aᶜ) : Dense A := by
  obtain ⟨base,hb⟩ := h
  have ho : IsOpenMap (parameterCoordinates base) :=
    ((isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding).isOpenMap
  apply dense_iff_inter_open.mpr
  intro U hu hn
  by_contra he
  have hs : U ⊆ Aᶜ := fun x hx hx' => he ⟨x,hx,hx'⟩
  have hp := (ho _ hu).measure_pos (μ := volume) (hn.image (parameterCoordinates base))
  exact hp.ne' (measure_mono_null (image_mono hs) hb)

theorem any_generic_family {T : ReducedTree (Fin 3)} (hT : Symmetric T)
    {P : Parameters T.support → Prop} (hp : Generically P)
    {V : Set (Parameters T.support)} (ho : IsOpen V) (hv : T.parameters ∈ V) :
    ∃ θ ∈ V, P θ ∧ contrast ⟨T.support, θ⟩ := by
  obtain ⟨A,_,ha,h⟩ := hp
  obtain ⟨θ,⟨hθ,hv'⟩,hc⟩ := generic_contrast hT (dense_of_conull ha) ho hv
  exact ⟨θ,hv',h θ hθ,hc⟩

theorem generic_primitives {V : Set (Parameters support)}
    (ho : IsOpen V) (hv : symmetricParameters ∈ V) :
    ∃ θ ∈ V, Structure.Generic ⟨support, θ⟩ ∧ contrast ⟨support, θ⟩ :=
  any_generic_family tree_symmetric (Structure.joint support) ho hv

theorem continuum :
    Symmetric tree ∧
    (∀ t ∈ Ioo (0:ℝ) 1, FullyMixedDiagonalVE tree t) ∧
    (∀ β, sveSet tree β = {fun _ => (1/2:ℝ)}) ∧
    lsveSet tree = {fun _ => (1/2:ℝ)} ∧ contrast tree :=
  ⟨tree_symmetric,fullyMixedDiagonalVE_of_symmetric tree_symmetric,
    sveSet_of_symmetric tree_symmetric,lsveSet_of_symmetric tree_symmetric,
    contrast_of_interval zero_lt_one (fullyMixedDiagonalVE_of_symmetric tree_symmetric)⟩

end CQL.ValuationLimits
