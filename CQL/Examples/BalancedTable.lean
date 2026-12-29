module

public import CQL.Equilibrium.BalancedBinary
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The unequal-mass balanced example

December 24, Appendix I.1, physical p. 149, lines 9481–9493.
The printed classes 1, 2, 3 are represented by 0, 1, 2.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open BinaryConstantSum

def support : MenuSupport (Fin 3) where
  menus := {{0,1},{0,2},{1,2}}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

def ab : Menu support := ⟨{0,1}, by decide⟩
def ac : Menu support := ⟨{0,2}, by decide⟩
def bc : Menu support := ⟨{1,2}, by decide⟩

private theorem sum_rows (f : Menu support → ℝ) :
    ∑ ω, f ω = f ab + f ac + f bc := by
  rw [show (Finset.univ : Finset (Menu support)) = {ab,ac,bc} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- The actual supported table, with both signs of the centered payoff. -/
def tree : ReducedTree (Fin 3) where
  support := support
  parameters := {
    mass := fun ω => if ω = ab then 1/28 else if ω = ac then 20/28 else 7/28
    mass_pos := by intro ω; split_ifs <;> norm_num
    sum_mass := by
      rw [sum_rows]
      norm_num [show ac ≠ ab by decide, show bc ≠ ab by decide, show bc ≠ ac by decide]
    payoff := fun i =>
      if i.1 = ab then (if i.2.val = 0 then 1 else -1)
      else if i.1 = ac then (if i.2.val = 0 then -1/20 else 1/20)
      else (if i.2.val = 1 then 1/7 else -1/7)
  }

theorem table :
    tree.support.menus = {{0,1},{0,2},{1,2}} ∧
    mass0 tree {0,1} = 1/28 ∧ mass0 tree {0,2} = 20/28 ∧ mass0 tree {1,2} = 7/28 ∧
    payoff0 tree {0,1} = ![1,-1,0] ∧ payoff0 tree {0,2} = ![-1/20,0,1/20] ∧
    payoff0 tree {1,2} = ![0,1/7,-1/7] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mass0_of_mem _ (by decide)]; rfl
  · rw [mass0_of_mem _ (by decide)]; rfl
  · rw [mass0_of_mem _ (by decide)]; rfl
  all_goals funext s; fin_cases s
  all_goals first
    | rw [payoff0_of_notMem _ _ (by decide)]; rfl
    | rw [payoff0_of_mem _ (by decide) (by decide)]; rfl

theorem binary : BinaryConstantSum tree 0 := by
  refine ⟨by decide,fun s r hm => ?_⟩
  have he : ∀ s r, {s,r} ∈ tree.support.menus →
      s = 0 ∧ r = 1 ∨ s = 0 ∧ r = 2 ∨ s = 1 ∧ r = 2 ∨
      s = 1 ∧ r = 0 ∨ s = 2 ∧ r = 0 ∨ s = 2 ∧ r = 1 := by decide
  obtain ⟨_,_,_,_,u,v,w⟩ := table
  rcases he s r hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | rw [u] | rw [v] | rw [w] | rw [Finset.pair_comm]
  all_goals norm_num [u,v,w]

theorem edges :
    B tree 0 0 1 = 1/28 ∧ B tree 0 1 2 = 1/28 ∧ B tree 0 0 2 = -1/28 := by
  obtain ⟨_,p,q,r,u,v,w⟩ := table
  norm_num [B,p,q,r,u,v,w]

theorem diagonal (i : Fin 3) : B tree 0 i i = 0 := by
  linarith [binary.skew i i]

theorem balanced : Balanced tree 0 := by
  refine ⟨binary,fun s => ?_⟩
  obtain ⟨f,g,h⟩ := edges
  fin_cases s <;> norm_num [Fin.sum_univ_succ,diagonal,binary.skew 0 1,
    binary.skew 0 2,binary.skew 1 2,f,g,h]

theorem availability_eq : availability tree = ![21/28,8/28,27/28] := by
  obtain ⟨_,p,q,r,_⟩ := table
  have d (s : Fin 3) : mass0 tree {s} = 0 := mass0_of_notMem tree (binary.no_singleton s)
  funext s
  rw [← binary.sum_pairMass]
  fin_cases s <;> norm_num [Fin.sum_univ_succ,d,Finset.pair_comm (1 : Fin 3) 0,
    Finset.pair_comm (2 : Fin 3) 0,Finset.pair_comm (2 : Fin 3) 1,p,q,r]

end CQL.Examples.BalancedExample
