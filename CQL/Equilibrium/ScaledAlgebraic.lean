module

public import CQL.Core.Equilibrium
public import CQL.Math.ExpTangentReduction
import Mathlib.RingTheory.Algebraic.Basic

/-!
# An algebraic locus for finite-sensitivity equilibria

For the December B.1(i) fiber, scale valuations by sensitivity. The
scaled tuple is rational in its exponentials over a finite list of
real parameters. Recover the valuation by assessment at sensitivity
one. This also handles zero sensitivity, without dividing by it.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) (β : Sensitivity)

def parameters : Set ℝ :=
  insert (β : ℝ) (range T.parameters.mass ∪
    range (fun p : Menu T.support × S => payoff0 T p.1.val p.2))

theorem parameters_finite : (parameters T β).Finite :=
  ((finite_range _).union (finite_range _)).insert _

theorem assessment_in_field (v : Valuation S) (P : Subfield ℝ)
    (hp : parameters T β ⊆ P) (he : ∀ i, Real.exp (β * v i) ∈ P) (s : S) :
    assessment T β v s ∈ P := by
  have hm (ω : Menu T.support) : T.parameters.mass ω ∈ P :=
    hp (.inr (.inl (mem_range_self ω)))
  have hu (ω : Menu T.support) : payoff0 T ω.val s ∈ P :=
    hp (.inr (.inr ⟨(ω,s),rfl⟩))
  have hl (ω : Menu T.support) : logit β v ω.val s ∈ P := by
    unfold logit
    split
    · exact P.div_mem (he s) (sum_mem fun i _ => he i)
    · exact P.zero_mem
  exact P.div_mem
    (sum_mem fun ω _ => P.mul_mem (P.mul_mem (hm ω) (hl ω)) (hu ω))
    (sum_mem fun ω _ => P.mul_mem (hm ω) (hl ω))

theorem scaled_algebraic {v : Valuation S} (hv : IsSVE T β v) (s : S) :
    IsAlgebraic (Subfield.closure
      (parameters T β ∪ range (fun j => Real.exp (β * v j)))) ((β : ℝ) * v s) := by
  let P := Subfield.closure (parameters T β ∪ range (fun j => Real.exp (β * v j)))
  have hp : parameters T β ⊆ P := fun _ h => Subfield.subset_closure (.inl h)
  have he (j : S) : Real.exp (β * v j) ∈ P :=
    Subfield.subset_closure (.inr ⟨j,rfl⟩)
  have hm : v s ∈ P := by
    rw [congrFun hv s]
    exact assessment_in_field T β v P hp he s
  exact isAlgebraic_algebraMap (A := ℝ) (⟨_,P.mul_mem (hp (mem_insert _ _)) hm⟩ : P)

theorem recover_scaled (v : Valuation S) :
    assessment T 1 (fun s => (β : ℝ) * v s) = assessment T β v := by
  have he : logitProfile T.support 1 (fun s => (β : ℝ) * v s) =
      logitProfile T.support β v := by
    apply Subtype.ext
    funext ω s
    simp [logitProfile,logit,logitDenom]
  unfold assessment rewardMass propensity
  rw [he]

theorem countable_of_obstruction (h : FieldObstruction S) :
    (sveSet T β).Countable := by
  have hcount := countable_exp_algebraic_locus h _ (parameters_finite T β).countable
  apply (hcount.image (assessment T 1)).mono
  intro v hv
  exact ⟨fun s => (β : ℝ) * v s,scaled_algebraic T β hv,(recover_scaled T β v).trans
    (show v = assessment T β v from hv).symm⟩

end CQL.ExpTangent
