module

public import CQL.StochasticCycle.Persistent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Varying just the first payoff in Figure 4

The perturbation leaves the physical support, the three menu masses
and every other conditional expectation untouched.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}

namespace Figure

def table (u : ℝ) : Θ :=
  (centeredTable.1, fun i => if i.2.val = 0 then u else centeredTable.2 i)

theorem primitives (u : ℝ) :
    (table u).a = 1/3 ∧ (table u).b = 1/3 ∧ (table u).c = 1/3 ∧
    (table u).u = u ∧ (table u).v = 1 ∧ (table u).w = -1 ∧
    (table u).z = 3/2 ∧ (table u).t = -3/4 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change -(3/2:ℝ)/2 = -3/4
  norm_num

theorem continuous_table : Continuous table := by
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro i
  change Continuous (fun t : ℝ => if i.2.val = 0 then t else centeredTable.2 i)
  by_cases he : i.2.val = 0
  · simp only [he, ite_true]
    exact continuous_id
  · simp only [he, ite_false]
    exact continuous_const

theorem centered : table 0 = centeredTable := by
  refine Prod.ext rfl ?_
  funext i
  change (if i.2.val = 0 then (0:ℝ) else centeredTable.2 i) = centeredTable.2 i
  split
  · rename_i h
    obtain ⟨⟨w,hw⟩,⟨k,hk⟩⟩ := i
    change k = 0 at h
    subst k
    have ha : w = ab := by
      have hh : w = ab ∨ w = bc ∨ w = onlyC := by
        simpa [CQL.Cycling.support] using hw
      rcases hh with hh | hh | hh
      · exact hh
      · subst w; exact False.elim ((by decide : (0 : Classes) ∉ bc) hk)
      · subst w; exact False.elim ((by decide : (0 : Classes) ∉ onlyC) hk)
    subst w
    rfl
  · rfl

theorem corner_values (u : ℝ) :
    (table u).B 0 0 = 0 ∧ (table u).C 0 = -3/4 := by
  obtain ⟨ha,hb,hc,_,hv,hw,_,ht⟩ := primitives u
  norm_num [Θ.B, Θ.C, Θ.X, Θ.Y, ha,hb,hc,hv,hw,ht]

end Figure

end CQL.Cycling.Robust
