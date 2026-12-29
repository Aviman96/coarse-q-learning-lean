module

public import CQL.Examples.RobustTree
public import CQL.Welfare.EfficientGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Benchmarks for the perturbed AB, BC, C tree

December 24, lines 1197–1221, 6268–6294 and 6320–6330.
The two policies are fixed across a relatively open set of both probabilities
and payoffs. The oracle is defined by the common-score closure.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CQL.Cycling.Robust

theorem row_cases (ω : Menu support) : ω = rowAB ∨ ω = rowBC ∨ ω = rowC := by
  revert ω
  decide

/-- On AB select either A or B, on BC and the singleton select C. -/
def policy (takeB : Bool) : Selector support := fun ω =>
  if h : ω = rowAB then
    ⟨if takeB then 1 else 0, by rw [h]; cases takeB <;> decide⟩
  else
    ⟨2, by rcases row_cases ω with e | e | e
           · exact (h e).elim
           · rw [e]; decide
           · rw [e]; decide⟩

theorem strict_policy (takeB : Bool) :
    IsStrictSelector support (if takeB then ![0,1,2] else ![1,0,2]) (policy takeB) := by
  intro ω s hs hn
  rcases row_cases ω with rfl | rfl | rfl <;> cases takeB <;> fin_cases s
  all_goals first
    | exact (hn rfl).elim
    | exact ((show ¬ _ by decide) hs).elim
    | norm_num [policy, show rowBC ≠ rowAB by decide, show rowC ≠ rowAB by decide]

namespace Θ

variable (θ : Θ)

def d : ℝ := θ.v - θ.u
def e : ℝ := θ.z - θ.w
def avoid : ℝ := θ.a * θ.u + θ.b * θ.z + θ.c * θ.t

theorem welfare_policy (takeB : Bool) :
    welfare θ.tree (pureProfile (policy takeB)) =
      θ.a * (if takeB then θ.v else θ.u) + θ.b * θ.z + θ.c * θ.t := by
  rw [welfare_pureProfile θ.tree (policy takeB)]
  change ∑ ω : Menu support, θ.1.val ω * payoff0 θ.tree ω.val (policy takeB ω).val = _
  rw [sum_rows]
  cases takeB <;> rfl

theorem welfare_avoid : welfare θ.tree (pureProfile (policy false)) = θ.avoid :=
  θ.welfare_policy false

theorem unique_best (hd : θ.u < θ.v) (he : θ.w < θ.z) :
    UniqueBest θ.tree (policy true) := by
  obtain ⟨hab, hbc, _⟩ := θ.payoff_table
  intro ω s hs hn
  rcases row_cases ω with rfl | rfl | rfl
  · change payoff0 θ.tree ab s < payoff0 θ.tree ab 1
    rw [hab]
    fin_cases s <;> first | exact hd | exact (hn rfl).elim | exact (by contradiction)
  · change payoff0 θ.tree bc s < payoff0 θ.tree bc 2
    rw [hbc]
    fin_cases s <;> first | exact he | exact (hn rfl).elim | exact (by contradiction)
  · have hs' : s = 2 := Finset.mem_singleton.mp hs
    exact (hn hs').elim

theorem coarse_eq (hd : θ.u < θ.v) (he : θ.w < θ.z) :
    coarseWelfare θ.tree = θ.a * θ.v + θ.b * θ.z + θ.c * θ.t := by
  have hb := θ.unique_best hd he
  rw [coarseWelfare_eq_menuWelfare_of_strictScore hb (strict_policy true)]
  have heq : menuWelfare θ.tree = welfare θ.tree (pureProfile (policy true)) := by
    rw [welfare_pureProfile θ.tree (policy true)]
    simp only [menuWelfare, hb.menuMax_eq]
  exact heq.trans (θ.welfare_policy true)

theorem gap (hd : θ.u < θ.v) (he : θ.w < θ.z) :
    coarseWelfare θ.tree - θ.avoid = θ.a * θ.d := by
  rw [θ.coarse_eq hd he, avoid, d]
  ring

theorem avoid_lt_coarse (hd : θ.u < θ.v) (he : θ.w < θ.z) :
    θ.avoid < coarseWelfare θ.tree := by
  apply sub_pos.mp
  rw [θ.gap hd he]
  exact mul_pos θ.a_pos (sub_pos.mpr hd)

/-- Strict comparisons in F.3 with the positive denominators cleared. -/
def Good : Prop :=
  θ.u < θ.v ∧ θ.w < θ.z ∧ θ.w < θ.v ∧ θ.t < θ.z ∧
  (θ.c * θ.t + θ.b * θ.z) * (θ.e + θ.d) <
    (θ.e * θ.v + θ.d * θ.w) * (θ.c + θ.b) ∧ θ.a * θ.d < θ.b * θ.e / 2

theorem isOpen_good : IsOpen {θ : Θ | θ.Good} := by
  have hm (i : Menu support) : Continuous fun θ : Θ => θ.1.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have ha : Continuous a := hm rowAB
  have hb : Continuous b := hm rowBC
  have hc : Continuous c := hm rowC
  simp only [Good, ofPred_and, d, e, u, v, w, z, t]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

theorem good_plus : plus.Good := by
  norm_num [Good, d, e, u, v, w, z, t, a, b, c, plus, rowAB, rowBC, rowC,
    show bc ≠ ab by decide, show onlyC ≠ ab by decide, show onlyC ≠ bc by decide]

theorem plus_checks :
    (plus.e * plus.v + plus.d * plus.w) / (plus.e + plus.d) = 151/349 ∧
    plus.C 1 = 3/8 ∧ (3:ℝ)/8 < 151/349 ∧
    plus.a * plus.d = 33/100 ∧ plus.b * plus.e / 2 = 5/12 ∧ (33:ℝ)/100 < 5/12 := by
  norm_num [C, d, e, u, v, w, z, t, a, b, c, plus, rowAB, rowBC, rowC,
    show bc ≠ ab by decide, show onlyC ≠ ab by decide, show onlyC ≠ bc by decide]

theorem plus_values :
    plus.avoid = 19/75 ∧ coarseWelfare plus.tree = 7/12 ∧
      coarseWelfare plus.tree - plus.avoid = 33/100 := by
  rw [plus.coarse_eq good_plus.1 good_plus.2.1]
  norm_num [avoid, u, v, z, t, a, b, c, plus, rowAB, rowBC, rowC,
    show bc ≠ ab by decide, show onlyC ≠ ab by decide, show onlyC ≠ bc by decide]

end Θ

end CQL.Cycling.Robust
