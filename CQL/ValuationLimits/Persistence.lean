module

public import CQL.FoldIndex.Families

/-! # Specifying the perturbation family and orienting the local index -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open Regularity.Continuation FoldIndex Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {X : Type*} [TopologicalSpace X]

def essentialIn (p : X → Point H) (x : X) (v : Valuation S) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ y in 𝓝 x, ∃ w ∈ U, IsSVE (tree (p y)) (p y).2 w

theorem essential_iff (p : X → Point H) (x : X) (v : Valuation S) :
    essentialIn p x v ↔ ∀ U ∈ 𝓝 v,
      ∃ V ∈ 𝓝 x, ∀ y ∈ V, (U ∩ sveSet (tree (p y)) (p y).2).Nonempty := by
  constructor
  · intro h U hu
    exact ⟨_,h U hu,fun _ hy => hy⟩
  · intro h U hu
    obtain ⟨V,hV,hv⟩ := h U hu
    filter_upwards [hV] with y hy
    exact hv y hy

theorem continuous_family {p : X → Point H} {x : X} {v : Valuation S}
    (h : JointEssential (tree (p x)) (p x).2 v) (hc : ContinuousAt p x) :
    essentialIn p x v :=
  fun U hu => hc.tendsto.eventually (h U hu)

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem named_families :
    (JointEssential T β v ↔ essentialIn (id : Point T.support → _) (T.parameters,β) v) ∧
    (SensitivityEssential T β v ↔ essentialIn (fun b => (T.parameters,b)) β v) ∧
    (PayoffEssential T β v ↔ essentialIn
      (fun q => ((varyPayoff T q).parameters,β)) T.parameters.payoff v) ∧
    (MassEssential T β v ↔ essentialIn
      (fun m => ((varyMass T m).parameters,β)) (mass T) v) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem degree_convention :
    Degree.equilibriumIndex T β v = Degree.index (fun w => w - assessment T β w) v ∧
    (IsSVE T β v → Regularity.RegularAt T β v →
      Degree.equilibriumIndex T β v =
        if 0 < (fderiv ℝ (fun w => w - assessment T β w) v).det then 1 else -1) := by
  refine ⟨rfl,fun hv hr => ?_⟩
  have he : (fderiv ℝ (fun w => w - assessment T β w) v).det =
      Regularity.orientationDet T β v := Regularity.residual_jac T β v
  rw [he,Degree.regular_rule T β hv hr]

end CQL.ValuationLimits
