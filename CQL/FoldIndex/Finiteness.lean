module

public import CQL.Direct.AllFibers
public import CQL.Equilibrium.RegularOutside

/-!
# Finiteness of the set of fold points

Even before imposing genericity there are only finitely many singular
points, since the finite set of exceptional levels has finite fibers.
The conclusion counts points, including coincident critical levels.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Set Regularity
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

def singularSet (T : ReducedTree S) : Set (Valuation S × Sensitivity) :=
  {z | IsSVE T z.2 z.1 ∧ ¬ RegularAt T z.2 z.1}

theorem singular_finite (T : ReducedTree S) : (singularSet T).Finite := by
  let B : Set Sensitivity := (fun b : Sensitivity => (b:ℝ)) ⁻¹' ExpTangent.exceptional T
  have hb : B.Finite :=
    (Direct.finite_exceptional T).preimage (fun _ _ _ _ he => Subtype.ext he)
  have hc : (⋃ b ∈ B, (sveSet T b) ×ˢ ({b} : Set Sensitivity)).Finite :=
    hb.biUnion fun b _ => (Direct.finite_all_fibers T b).prod (finite_singleton _)
  apply hc.subset
  rintro ⟨v,b⟩ ⟨hv,hn⟩
  have hm : b ∈ B := by
    by_contra he
    exact hn (ExpTangent.regular_outside T he v hv)
  exact mem_biUnion hm ⟨hv,rfl⟩

end CQL.FoldIndex
