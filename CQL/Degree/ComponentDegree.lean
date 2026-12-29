module

public import CQL.Degree.Trace
public import CQL.Direct.Components
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Index conservation through exceptional levels

Trace comparison on overlapping neighborhoods is tested at a single
common regular sensitivity. This argument includes the left endpoint.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set Filter Regularity ExpTangent
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) {C : Sensitivity → Set (Valuation S)}

theorem regular_right (β : Sensitivity) :
    ∀ᶠ γ in 𝓝[>] β, Regular T γ := by
  let D := {γ : Sensitivity | (γ : ℝ) ∈ exceptional T}
  have hd : D.Finite := (Direct.finite_exceptional T).preimage NNReal.coe_injective.injOn
  have hc : (D \ {β})ᶜ ∈ 𝓝 β :=
    (show (D \ {β}).Finite from hd.sdiff).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hc,self_mem_nhdsWithin] with γ hγ h
  exact regular_outside T (fun h' => hγ ⟨h',ne_of_gt h⟩)

variable {T}

theorem Label.constancy (h : Label T C) :
    IsLocallyConstant (indexSum T C) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun β => ?_
  filter_upwards [(h.nearby β).eventually_nhds] with x hx
  obtain ⟨γ,h₁,h₂,h₃⟩ := (((h.nearby x).filter_mono nhdsWithin_le_nhds).and
    ((hx.filter_mono nhdsWithin_le_nhds).and (regular_right T x))).exists
  exact (h₁ h₃).symm.trans (h₂ h₃)

theorem Label.invariant (h : Label T C) (β γ : Sensitivity) :
    indexSum T C β = indexSum T C γ :=
  h.constancy.apply_eq_of_preconnectedSpace β γ

end CQL.Degree
