module

public import CQL.Equilibrium.ScaledAlgebraic
public import CQL.Dynamics.LocalSpectrum
import Mathlib.Tactic.Ring

/-!
# The normalized Jacobian over the field of scaled logits

The true response of the conditional payoff assessment at sensitivity
one is a rational expression in the exponentials of scaled valuations.
The generating parameters used below contain no varying sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Matrix Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def scaled (β : Sensitivity) (v : Valuation S) : Valuation S :=
  fun i => (β : ℝ) * v i

def coefficients (u : Valuation S) : Subfield ℝ :=
  Subfield.closure (parameters T 1 ∪ range (fun j => Real.exp (u j)))

def unitResponse (u : Valuation S) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (assessment T 1) u).toLinearMap

theorem parameters_mem (u : Valuation S) : parameters T 1 ⊆ coefficients T u :=
  fun _ h => Subfield.subset_closure (.inl h)

theorem score_mem (u : Valuation S) (i : S) :
    Real.exp ((↑(1 : Sensitivity) : ℝ) * u i) ∈ coefficients T u := by
  simp only [NNReal.coe_one,one_mul]
  exact Subfield.subset_closure (.inr ⟨i,rfl⟩)

theorem assessment_mem (u : Valuation S) (i : S) :
    assessment T 1 u i ∈ coefficients T u :=
  assessment_in_field T 1 u _ (parameters_mem T u) (score_mem T u) i

theorem response_mem (u : Valuation S) (i j : S) :
    unitResponse T u i j ∈ coefficients T u := by
  let P := coefficients T u
  have hp := parameters_mem T u
  have hm (ω : Menu T.support) : T.parameters.mass ω ∈ P :=
    hp (.inr (.inl (mem_range_self ω)))
  have hu (ω : Menu T.support) : payoff0 T ω.val i ∈ P :=
    hp (.inr (.inr ⟨(ω,i),rfl⟩))
  have hl (ω : Menu T.support) (s : S) : logit 1 u ω.val s ∈ P := by
    unfold logit
    split
    · exact P.div_mem (score_mem T u s) (sum_mem fun k _ => score_mem T u k)
    · exact P.zero_mem
  have hx : propensity T 1 u i ∈ P := sum_mem fun ω _ => P.mul_mem (hm ω) (hl ω i)
  change fderiv ℝ (assessment T 1) u (Pi.single j 1) i ∈ P
  rw [assessment_partial_eq_sum]
  exact P.mul_mem (P.div_mem (hp (mem_insert _ _)) hx)
    (sum_mem fun ω _ => P.mul_mem (P.mul_mem (P.mul_mem (hm ω) (hl ω i)) (hl ω j))
      (P.sub_mem (assessment_mem T u i) (hu ω)))

theorem scaled_matrix (β : Sensitivity) (v : Valuation S) :
    LinearMap.toMatrix' (normalizedJacobian T β v) =
      (β : ℝ) • unitResponse T (scaled β v) - 1 := by
  have hl (ω : Finset S) (i : S) : logit 1 (scaled β v) ω i = logit β v ω i := by
    simp [scaled,logit,logitDenom]
  have hx : propensity T 1 (scaled β v) = propensity T β v := by
    funext i
    simp only [propensity,selectionMass,logitProfile,hl]
  have he : assessment T 1 (scaled β v) = assessment T β v := recover_scaled T β v
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  change fderiv ℝ (assessment T β) v (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i =
    (β : ℝ) * fderiv ℝ (assessment T 1) (scaled β v) (Pi.single j 1) i - _
  rw [Pi.single_apply,assessment_partial_eq_sum,assessment_partial_eq_sum,hx,he]
  simp only [hl,NNReal.coe_one]
  ring

end CQL.ExpTangent
