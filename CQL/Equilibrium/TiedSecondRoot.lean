module

public import CQL.Equilibrium.TiedIteration

/-! The second iterate selects the same unique smooth equilibrium
in the fixed neighborhood of B.6. No diagonal change is used here. -/

@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Topology NNReal
namespace CQL.TiedBounds
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}
  (h : TiedBounds T u a r η C)
  {A : ℝ}

theorem second_root (ha : C ≤ A) (he : IsClosestConsistent T u) :
    ∀ᶠ β : Sensitivity in atTop, ∃ z ∈ h.tube A β, z ∈ ball u r ∧
      IsSVE T β z ∧
      (∀ y ∈ h.tube A β, assessment T β (assessment T β y) = y → y = z) ∧
      (∀ y ∈ closedBall u r, IsSVE T β y → y = z) ∧
      ‖z-u‖ ≤ (C * (1+A+r)) * (β : ℝ) * Real.exp (-((β : ℝ)*η)) := by
  filter_upwards [eventually_ge_atTop (1 : Sensitivity), h.eventual_invariant ha he,
    h.second_iterate ha he] with β hβ hi hh
  obtain ⟨q, _, hq, hm, hl⟩ := hh
  let D := h.tube A β
  let g := assessment T β
  let F : D → D := hm.restrict g D D
  have hc : ContractingWith q F^[2] := ⟨hq, fun x y => hl x.property y.property⟩
  have hA := h.const_pos.le.trans ha
  let : Nonempty D := ⟨⟨u, h.mem_tube hA⟩⟩
  let : CompleteSpace D := (h.closed_tube A β).isComplete.completeSpace_coe
  let p := hc.fixedPoint F^[2]
  have hg : g p.val = p.val := congrArg Subtype.val hc.isFixedPt_fixedPoint_iterate
  have unique (y : Valuation S) (hy : y ∈ D) (hyf : g (g y) = y) : y = p.val := by
    have H : Function.IsFixedPt F^[2] (⟨y, hy⟩ : D) := Subtype.ext hyf
    exact congrArg Subtype.val (hc.fixedPoint_unique H)
  have inside : g p.val ∈ ball u r := (hi p.property).1
  rw [hg] at inside
  refine ⟨p.val, p.property, inside, hg.symm, unique, ?_, ?_⟩
  · intro y hy hyf
    have f : g y = y := Eq.symm hyf
    exact unique y (h.fixed_mem_tube ha hβ hy hyf) (by rw [f,f])
  · have eq : closestAssessment T u = u := (funext he).symm
    have bound := h.tube_error hA hβ p.property
    change ‖g p.val - closestAssessment T u‖ ≤ _ at bound
    rw [hg, eq] at bound
    exact bound

end CQL.TiedBounds
