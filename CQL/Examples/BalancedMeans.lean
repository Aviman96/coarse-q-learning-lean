module

public import CQL.Examples.BalancedTable
public import CQL.Examples.BalancedGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact conditional assessment in scaled gaps

December 24, Appendix I.1, physical p. 149, lines 9497–9503.
The formulas hold at every finite sensitivity, including zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open BinaryConstantSum Real

def gaps (β : Sensitivity) (v : Valuation (Fin 3)) : ℝ × ℝ :=
  (β * (v 0 - v 2), β * (v 1 - v 2))

private theorem shares (β : Sensitivity) (v : Valuation (Fin 3))
    (s : Fin 3) (f : Fin 3 → ℝ) (hf : f s = 0) :
    let a := ![exp (gaps β v).1, exp (gaps β v).2, 1]
    ∑ r, f r * logit β v {s,r} s = ∑ r, f r * (a s / (a s + a r)) := by
  intro a
  have he (r : Fin 3) : exp (β * (v r + -v 2)) = a r := by
    fin_cases r
    · rfl
    · rfl
    · simp [a]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : s = r
  · subst r
    simp [hf]
  rw [← logit_add_const β v (-v 2), logit_of_mem _ _ (by simp : s ∈ ({s,r} : Finset (Fin 3)))]
  rw [logitDenom,Finset.sum_pair h,he,he]

/-- The three rational functions are the actual CQL conditional means. -/
theorem assessment_eq (β : Sensitivity) (v : Valuation (Fin 3)) :
    assessment tree β v = ![g1 (gaps β v), g2 (gaps β v), g3 (gaps β v)] := by
  obtain ⟨_,p,q,r,_⟩ := table
  obtain ⟨f,g,h⟩ := edges
  have d (i : Fin 3) : mass0 tree {i} = 0 := mass0_of_notMem tree (binary.no_singleton i)
  have p' : mass0 tree {1,0} = 1/28 := by rw [Finset.pair_comm,p]
  have q' : mass0 tree {2,0} = 20/28 := by rw [Finset.pair_comm,q]
  have r' : mass0 tree {2,1} = 7/28 := by rw [Finset.pair_comm,r]
  funext s
  apply mul_right_cancel₀ (propensity_pos tree β v s).ne'
  have he := binary.centered_reward β v s
  rw [zero_mul,sub_zero] at he
  have hl : propensity tree β v s = ∑ i, mass0 tree {s,i} * logit β v {s,i} s :=
    (binary.sum_pairs s (fun ω => logit β v ω s)).symm
  rw [assessment_mul_propensity,he,hl,shares β v s (B tree 0 s) (diagonal s),
    shares β v s (fun i => mass0 tree {s,i}) (by simp [d])]
  fin_cases s <;> norm_num [Fin.sum_univ_succ,diagonal,binary.skew 0 1,binary.skew 0 2,
    binary.skew 1 2,f,g,h,p,q,r,p',q',r',d,g1,g2,g3]
  all_goals field_simp; ring

end CQL.Examples.BalancedExample
