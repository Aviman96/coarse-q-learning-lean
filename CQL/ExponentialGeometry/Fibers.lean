module

public import CQL.ExponentialGeometry.Graph
public import CQL.Direct.AllFibers

/-!
# The fixed-sensitivity obstruction and its finite projection upgrade

December 24, Main.ax (physical page 15) and Appendix B, lines 2824–2858.
The logarithmic-derivative obstruction gives countability before any
projection argument. A countable unary zero projection cannot contain
an interval. Applying this to each exponentiated valuation coordinate
gives a finite set even for a singular fiber.
-/

@[expose] public section
noncomputable section
namespace CQL.ExponentialGeometry
open ExpTangent RealExp Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S) (β : Sensitivity)

/-- The scaled tuples algebraic over the tree constants, the sensitivity
and the exponentials of the tuple entries. -/
def algebraicLocus : Set (Valuation S) :=
  {u | ∀ i, IsAlgebraic
    (Subfield.closure (parameters T β ∪ range (fun j => Real.exp (u j)))) (u i)}

/-- The field obstruction is proved in the ordinary library. Scaling
identifies every equilibrium with a point of the countable exceptional
locus, with the original valuation recovered by assessment at one. -/
theorem scaled_fiber :
    (parameters T β).Finite ∧ (algebraicLocus T β).Countable ∧
    ∀ v : Valuation S, IsSVE T β v ↔
      (fun i => (β : ℝ) * v i) ∈ algebraicLocus T β ∧
      v = assessment T 1 (fun i => (β : ℝ) * v i) := by
  refine ⟨parameters_finite T β,
    countable_exp_algebraic_locus (field_obstruction S) _ (parameters_finite T β).countable, ?_⟩
  intro v
  rw [recover_scaled]
  exact ⟨fun h => ⟨scaled_algebraic T β h, h⟩, And.right⟩

/-- At zero the scaled tuple vanishes and the weights are all one. -/
theorem zero_fiber :
    sveSet T 0 = {assessment T 1 0} ∧ assessment T 1 0 = rationalMap T (fun _ => 1) := by
  constructor
  · ext v
    change IsSVE T 0 v ↔ v = assessment T 1 0
    rw [IsSVE, ← recover_scaled]
    simp only [NNReal.coe_zero, zero_mul]
    rfl
  · rw [assessment_eq]
    apply congrArg (rationalMap T)
    funext i
    simp [weights]

/-- Every continuous selection on a preconnected parameter set is constant
at fixed sensitivity. This step uses countability alone. -/
theorem constant_on {X : Type*} [TopologicalSpace X] {I : Set X} {v : X → Valuation S}
    (hi : IsPreconnected I) (hc : ContinuousOn v I) (he : ∀ t ∈ I, IsSVE T β (v t)) :
    ∀ s ∈ I, ∀ t ∈ I, v s = v t := by
  have hs : v '' I ⊆ sveSet T β := by
    rintro _ ⟨t, ht, rfl⟩
    exact he t ht
  have h := isTotallyDisconnected_sveSet T β _ hs (hi.image v hc)
  exact fun _ ha _ hb => h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

theorem constant_analytic_arc {I : Set ℝ} {v : ℝ → Valuation S}
    (hi : IsPreconnected I) (ha : AnalyticOn ℝ v I) (he : ∀ t ∈ I, IsSVE T β (v t)) :
    ∀ s ∈ I, ∀ t ∈ I, v s = v t :=
  constant_on T β hi ha.continuousOn he

/-- The denominator-free graph and the residual used by the projection
theorems have exactly the same zeros. -/
theorem graph_equation :
    Term (equation T) ∧ {x : Domain S | equation T x = 0} = {x | IsSVE T x.1 x.2} ∧
      {x : Domain S | equation T x = 0} = {x | residual T x = 0} := by
  refine ⟨equation_term T, Set.ext fun x => equation_zero T x.1 x.2, Set.ext fun x => ?_⟩
  exact (equation_zero T x.1 x.2).trans (residual_zero T x.1 x.2).symm

/-- Use exp(vᵢ), an injective positive coordinate, as the nonnegative
projection variable. This works even at β = 0. -/
theorem coordinate_projection (i : S) :
    Term (fiberTest T β i) ∧
      zeroProjection (fiberTest T β i) = (fun v => Real.exp (v i)) '' sveSet T β ∧
      (zeroProjection (fiberTest T β i)).Finite := by
  refine ⟨fiberTest_term T β i, fiberTest_projection T β i,
    Direct.finite_countable_projection (fiberTest_term T β i) ?_⟩
  rw [fiberTest_projection]
  exact (countable_sveSet T β).image _

end CQL.ExponentialGeometry
