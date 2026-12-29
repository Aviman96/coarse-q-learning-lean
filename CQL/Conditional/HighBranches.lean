module

public import CQL.Conditional.AllFibers
public import CQL.Conditional.TailLimits
public import CQL.Equilibrium.IntervalBranches
public import CQL.Equilibrium.FinalInterval

/-!
# Disjoint global analytic graphs and the high-sensitivity limit

December Main Theorem 1(ii), B.1(ii). The exceptional set is the exact
set of sensitivities admitting a nonhyperbolic root. The cutoff is its
largest element, or zero when it is empty.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open ExpTangent Regularity Set Tail Filter
open scoped Topology
universe u
variable {S : Type u} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable (X04 : RealExpProjectionInput.{u})

include X04

theorem analytic_intervals :
    (exceptional T).Finite ∧ exceptional T ⊆ Ioi 0 ∧
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → IsPreconnected I → I ⊆ Ioi 0 \ exceptional T →
      ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → ℝ → Valuation S, Sections T I b := by
  refine ⟨finite_exceptional T X04,exceptional_pos T,?_⟩
  intro I ho hn hp hi
  exact interval_branches T ho hn hp (fun _ hx => (hi hx).1)
    (fun _ hx => regular_outside T (hi hx).2)

/-- The exhaustive graphs range over the whole unbounded regular interval.
The finite range of their valuation limits need not be indexed injectively. -/
theorem high_branches :
    ∃ B : Sensitivity, IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ) ∧
      ∃ n : ℕ, 0 < n ∧ ∃ (b : Fin n → ℝ → Valuation S)
        (x : Fin n → Valuation S) (q : Fin n → ChoiceProfile T.support),
        Sections T (Ioi (B : ℝ)) b ∧
        (∀ i, Converges T (fun β : Sensitivity => b i β) (x i) (q i)) ∧
        lsveSet T = range x ∧ (lsveSet T).Finite ∧ (lsveSet T).Nonempty ∧ lsveSet T ⊆ veSet T := by
  obtain ⟨B,hB,hr⟩ := final_interval T (finite_exceptional T X04)
  obtain ⟨n,hn,b,ha,he⟩ := interval_branches T isOpen_Ioi nonempty_Ioi isPreconnected_Ioi
    (Ioi_subset_Ioi B.property) hr
  have hs : Sections T (Ioi (B : ℝ)) b := ⟨ha,he⟩
  let v (i : Fin n) (β : Sensitivity) := b i β
  obtain ⟨x,q,h,eq,hf⟩ := finite_tail_limits T X04 v (Sections.continuous_tail T hs)
    (Sections.exhaust_tail T hs)
  exact ⟨B,hB,n,hn,b,x,q,hs,h,eq,hf,⟨x ⟨0,hn⟩,(h ⟨0,hn⟩).2.2.1⟩,lsveSet_subset_veSet T⟩

end CQL.Conditional
