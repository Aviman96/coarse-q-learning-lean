module

public import CQL.Conditional.ExceptionalLevels
public import CQL.Equilibrium.ExceptionalProjection
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# December B.1(i) under the existing unary exponential projection input

For every fixed tree, every finite-sensitivity fiber is finite, and a
finite set of positive sensitivities suffices for hyperbolicity of all
equilibria under both dynamics. No genericity assumption enters. The
only external mathematical argument is exactly the same projection
hypothesis as in Q-001.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open RealExp ExpTangent Set
universe u

theorem finite_countable_projection (X04 : RealExpProjectionInput.{u})
    {I : Type u} [Fintype I] {f : Domain I → ℝ} (hf : Term f)
    (hc : (zeroProjection f).Countable) : (zeroProjection f).Finite := by
  rcases X04 I f hf with h | ⟨a,b,hab,hs⟩
  · exact h
  · obtain ⟨c,he,hc⟩ := (hc.dense_compl ℝ).exists_between hab
    exact (he (hs hc)).elim

variable {S : Type u} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem finite_all_fibers (X04 : RealExpProjectionInput.{u}) (β : Sensitivity) :
    (sveSet T β).Finite := by
  classical
  let A (i : S) := (fun v => Real.exp (v i)) '' sveSet T β
  have ha (i : S) : (A i).Finite := by
    have hc : (A i).Countable := (countable_sveSet T β).image _
    unfold A at hc ⊢
    rw [← fiberTest_projection] at hc ⊢
    exact finite_countable_projection X04 (fiberTest_term T β i) hc
  have : ∀ i, Finite (A i) := fun i => finite_coe_iff.mpr (ha i)
  let F (v : sveSet T β) (i : S) : A i := ⟨_,mem_image_of_mem _ v.property⟩
  apply finite_coe_iff.mp
  apply Finite.of_injective F
  intro v w h
  apply Subtype.ext
  funext i
  exact Real.exp_injective (congrArg Subtype.val (congrFun h i))

theorem finite_exceptional (X04 : RealExpProjectionInput.{u}) :
    (exceptional T).Finite := by
  have hc := countable_exceptional T
  rw [exceptional_projection] at hc ⊢
  exact finite_countable_projection X04 (exceptionalTest_term T) hc

theorem hyperbolicity_all_trees (X04 : RealExpProjectionInput.{u}) :
    ∃ B : Set ℝ, B.Finite ∧ B ⊆ Ioi 0 ∧
      ∀ β : Sensitivity, (β : ℝ) ∉ B → ∀ v, IsSVE T β v →
        HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
        HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v)) :=
  ⟨exceptional T,finite_exceptional T X04,exceptional_pos T,
    fun _ hb _ hv => hyperbolic_outside T hb hv⟩

end CQL.Conditional
