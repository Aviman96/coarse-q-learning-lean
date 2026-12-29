module

public import CQL.ThreeArguments.Degree
public import CQL.ThreeArguments.Signs
public import CQL.Structure.Fixed

/-! # The finite exceptional set and the signed local degrees -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open Degree Regularity

theorem exceptional_exact (T : ReducedTree S) (β : Sensitivity) :
    (β:ℝ) ∈ ExpTangent.exceptional T ↔ ¬ Hyperbolic T β := by
  constructor
  · rintro ⟨b,hb,v,hv,hn⟩ hh
    have he : b = β := Subtype.ext hb
    subst b
    exact hn (hh _ hv)
  · intro hn
    by_contra hm
    exact hn (fun v hv => ((Structure.fixed T).regularity hm hv).1)

theorem fixed_range (T : ReducedTree S) :
    ∃ B : Set ℝ, B.Finite ∧ B ⊆ Ioi 0 ∧
      ∀ β : Sensitivity, (β:ℝ) ∉ B → Hyperbolic T β := by
  have h := Structure.fixed T
  exact ⟨_,h.levels.1,h.levels.2,fun _ hb _ hv => (h.regularity hb hv).1⟩

theorem zero_allowed (T : ReducedTree S) : Hyperbolic T 0 := by
  obtain ⟨B,_,hB,h⟩ := fixed_range T
  exact h _ fun hh => lt_irrefl (0:ℝ) (hB hh)

theorem signed_local (hv : IsSVE T β v) (hh : Hyperbolic T β) :
    (∃ U : Set (Valuation S), IsOpen U ∧ U ∩ sveSet T β = {v}) ∧
    equilibriumIndex T β v = if 0 < d T β v then 1 else -1 := by
  have hr := regular_of_hyperbolic T β hh v hv
  exact ⟨isolated T hv hr,regular_rule T β hv hr⟩

theorem total [Fintype ↥(sveSet T β)] (hh : Hyperbolic T β) :
    ∑ v : ↥(sveSet T β), (if 0 < d T β v then (1:ℤ) else -1) = 1 := by
  refine Eq.trans ?_ (sum_on_box (regular_of_hyperbolic T β hh))
  exact Finset.sum_congr rfl fun v _ => (signed_local v.property hh).2.symm

end CQL.ThreeArguments
