module

public import CQL.Equilibrium.ExceptionalCount
public import CQL.Equilibrium.ClassShift
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Regularity outside the countable exceptional set

A singular normalized Jacobian would have a zero characteristic root.
Thus the countable list also contains every singularity, and the good
sensitivities meet each nonempty positive open interval. No generic
parameter is required.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Regularity Polynomial Set

theorem det_ne_of_hyperbolic {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E)
    (h : HyperbolicSpectrum (complexCharacteristicRoots L)) : LinearMap.det L ≠ 0 := by
  intro hn
  rw [LinearMap.det_eq_sign_charpoly_coeff] at hn
  have hc : L.charpoly.coeff 0 = 0 :=
    (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have he : aeval (0 : ℂ) L.charpoly = 0 := by
    rw [← coeff_zero_eq_aeval_zero',hc,map_zero]
  exact h 0 (mem_aroots.mpr ⟨(LinearMap.charpoly_monic _).ne_zero,he⟩) rfl

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem regular_outside {β : Sensitivity} (hb : (β : ℝ) ∉ exceptional T) :
    Regular T β :=
  fun _ hv => det_ne_of_hyperbolic _ (hyperbolic_outside T hb hv).1

theorem good_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ β : Sensitivity, (β : ℝ) ∈ Ioo a b ∧ Regular T β ∧
      ∀ v, IsSVE T β v →
        HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
        HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v)) := by
  obtain ⟨t,ht,hi⟩ := ((countable_exceptional T).dense_compl ℝ).exists_between hab
  let β : Sensitivity := ⟨t,ha.trans hi.1.le⟩
  have hb : (β : ℝ) ∉ exceptional T := ht
  exact ⟨β,hi,regular_outside T hb,fun _ => hyperbolic_outside T hb⟩

end CQL.ExpTangent
