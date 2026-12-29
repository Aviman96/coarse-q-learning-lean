module

public import CQL.Conditional.ExceptionalLevels
public import CQL.Equilibrium.AvoidedLevels
public import CQL.Equilibrium.RationalObservations
public import CQL.Equilibrium.TailPairs

/-!
# Limits on any continuous tail of equilibria

The sole external input is the same consequence of X04 as in Q-001.
It is applied to individual levels, using a countable exceptional
list from the rational fibers. No definability of the chosen continuous
branch or choice of a monotonicity partition is required.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open RealExp Tail ExpTangent Filter Set
open scoped Topology
universe u
variable {S : Type u} [Fintype S] [DecidableEq S] (T : ReducedTree S)
variable (X04 : RealExpProjectionInput.{u})

include X04

theorem finite_hit {f : Domain S → ℝ} (hf : Term f)
    {c : ℝ} (hc : c ∉ rationalValues T f) :
    (zeroProjection (hit T f c)).Finite := by
  rcases X04 S _ (hit_term T f hf c) with h | ⟨a,b,hab,hs⟩
  · exact h
  · exact (hit_no_interval T f hc hab hs).elim

variable {a : Sensitivity} {v : Sensitivity → Valuation S}

theorem observation_limit (hv : ∀ᶠ β in atTop, IsSVE T β (v β))
    {f : Domain S → ℝ} (hf : Term f)
    (hc : ContinuousOn (fun β => f (β,v β)) (Ioi a))
    {m M : ℝ} (hb : ∀ᶠ β in atTop, f (β,v β) ∈ Icc m M) :
    ∃ x : ℝ, Tendsto (fun β => f (β,v β)) atTop (𝓝 x) := by
  apply limit_of_avoided_levels hc hb (rationalValues_countable T f)
  intro c hd
  filter_upwards [hv,eventual_avoidance T f (finite_hit T X04 hf hd)] with β hs he
  exact he _ hs

/-- Every continuous selection on a final interval has joint limits,
including menu-choice probabilities on the faces of the simplices. -/
theorem continuous_tail_limits (hv : ∀ᶠ β in atTop, IsSVE T β (v β))
    (hc : ContinuousOn v (Ioi a)) : ∃ x q, Converges T v x q := by
  apply pair_limit T hv
  · intro i
    refine observation_limit T X04 hv (.coord i)
      ((continuous_apply i).comp_continuousOn hc) (m := payoffMin T i) (M := payoffMax T i) ?_
    filter_upwards [hv] with β hs
    have h := sveSet_subset_payoffBox T β hs
    exact ⟨h.1 i,h.2 i⟩
  · intro ω i
    have ht := (continuous_logitProfile_joint T.support).comp_continuousOn
      (hc.prodMk continuousOn_id)
    exact observation_limit T X04 hv (probability_term ω.val i)
      ((continuous_choiceProfile_entry ω i).comp_continuousOn ht)
      (m := 0) (M := 1) (.of_forall fun β =>
        ⟨logit_nonneg β _ _ _,logit_le_one β _ _ _⟩)

theorem finite_tail_limits {I : Type*} [Finite I]
    (b : I → Sensitivity → Valuation S) (hc : ∀ i, ContinuousOn (b i) (Ioi a))
    (hex : ∀ᶠ β in atTop, range (fun i => b i β) = sveSet T β) :
    ∃ (x : I → Valuation S) (q : I → ChoiceProfile T.support),
      (∀ i, Converges T (b i) (x i) (q i)) ∧ lsveSet T = range x ∧ (lsveSet T).Finite := by
  have hn (i : I) : ∀ᶠ β in atTop, IsSVE T β (b i β) := by
    filter_upwards [hex] with β he
    change b i β ∈ sveSet T β
    rw [← he]
    exact mem_range_self i
  choose x q h using fun i => continuous_tail_limits T X04 (hn i) (hc i)
  exact ⟨x,q,h,limiting_set T hex h⟩

end CQL.Conditional
