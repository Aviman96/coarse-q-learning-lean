module

public import CQL.Equilibrium.ComplexTerms
public import CQL.Equilibrium.SingularProjection
public import CQL.Dynamics.LocalSpectrum

/-!
# Exponential equations for a fixed fiber and for an imaginary root

Use one real base and S real fiber coordinates. For the spectral
test there is one extra real coordinate, the imaginary part of the
candidate characteristic root. The determinant is evaluated via its
two real components.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open RealExp Regularity Matrix Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def residual (x : Domain S) : ℝ := ∑ i, (x.2 i - assessment T x.1 x.2 i)^2

theorem residual_nonneg (x : Domain S) : 0 ≤ residual T x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_zero (β : Sensitivity) (v : Valuation S) :
    residual T (β,v) = 0 ↔ IsSVE T β v := by
  unfold residual
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [IsSVE,sub_eq_zero,funext_iff]

theorem residual_term : Term (residual T) := by
  unfold residual
  simp only [sq]
  exact Term.sum _ fun i _ =>
    ((Term.coord i).sub (assessment_term T i)).mul ((Term.coord i).sub (assessment_term T i))

/-- The base is the exponential of a coordinate and is always positive. -/
def fiberTest (β : Sensitivity) (i : S) (x : Domain S) : ℝ :=
  residual T (β,x.2) + (x.1.val - Real.exp (x.2 i))^2

theorem fiberTest_term (β : Sensitivity) (i : S) : Term (fiberTest T β i) := by
  have hr := (residual_term T).substitute (fun x : Domain S => (β,x.2))
    (.parameter β.val) (fun j => .coord j)
  have he := (Term.base (I := S)).sub (Term.coord i).exp
  unfold fiberTest
  simp only [sq]
  exact hr.add (he.mul he)

theorem fiberTest_projection (β : Sensitivity) (i : S) :
    zeroProjection (fiberTest T β i) = (fun v => Real.exp (v i)) '' sveSet T β := by
  ext b
  constructor
  · rintro ⟨a,rfl,v,h⟩
    change residual T (β,v) + ((a : ℝ) - Real.exp (v i))^2 = 0 at h
    obtain ⟨hr,he⟩ := (add_eq_zero_iff_of_nonneg (residual_nonneg T _) (sq_nonneg _)).mp h
    exact ⟨v,(residual_zero T β v).mp hr,(sub_eq_zero.mp (sq_eq_zero_iff.mp he)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨⟨_,(Real.exp_pos (v i)).le⟩,rfl,v,?_⟩
    change residual T (β,v) + (Real.exp (v i) - Real.exp (v i))^2 = 0
    rw [(residual_zero T β v).mpr hv,sub_self]
    simp

omit [Fintype S] in
theorem probability_term (ω : Finset S) (i : S) :
    Term (fun x : Domain S => logit x.1 x.2 ω i) := by
  by_cases hi : i ∈ ω
  · simp only [logit_of_mem _ _ hi,logitDenom]
    exact (Term.base.mul (.coord i)).exp.div
      (Term.sum _ fun j _ => (Term.base.mul (.coord j)).exp)
  · simp only [logit_of_notMem _ _ hi]
    exact .parameter _

theorem jacobian_term (i j : S) :
    Term (fun x : Domain S => LinearMap.toMatrix' (normalizedJacobian T x.1 x.2) i j) := by
  change Term (fun x : Domain S =>
    fderiv ℝ (assessment T x.1) x.2 (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i)
  simp_rw [assessment_partial_eq_sum]
  refine Term.sub ((Term.base.div (propensity_term T i)).mul ?_) (.parameter _)
  exact Term.sum _ fun ω _ =>
    (((Term.parameter _).mul (probability_term ω.val i)).mul (probability_term ω.val j)).mul
      ((assessment_term T i).sub (.parameter _))

end CQL.ExpTangent
