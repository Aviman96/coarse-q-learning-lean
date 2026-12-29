module

public import CQL.Core.Equilibrium
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# State domains and reduced-tree vector fields

Appendix A, lines 162–215 and 408–431 (PDF pp. 48–49, 51–52).
The joint field uses coordinates `(v,x)`. The sufficient-statistic field uses
`(x,y)` with `y = x * v` pointwise. Their formulas are defined in ambient
coordinates for differentiation. A model trajectory has positive frequencies
of total mass one at every time in its domain.
-/

@[expose] public section

noncomputable section

namespace CQL

/-- The open frequency domain for ambient differentiation. -/
def positiveFrequencyDomain (S : Type*) : Set (Valuation S) :=
  Set.univ.pi (fun _ => Set.Ioi 0)

@[simp] theorem mem_positiveFrequencyDomain {S : Type*} {x : Valuation S} :
    x ∈ positiveFrequencyDomain S ↔ ∀ s, 0 < x s := by simp [positiveFrequencyDomain]

theorem isOpen_positiveFrequencyDomain (S : Type*) [Fintype S] :
    IsOpen (positiveFrequencyDomain S) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)

/-- The manuscript's joint phase space in the order `(v,x)`. -/
def jointStateDomain (S : Type*) [Fintype S] : Set (Valuation S × Valuation S) :=
  Set.univ ×ˢ positiveSimplex S

/-- The manuscript's sufficient-statistic phase space in the order `(x,y)`. -/
def sufficientStateDomain (S : Type*) [Fintype S] : Set (Valuation S × Valuation S) :=
  positiveSimplex S ×ˢ Set.univ

/-- Admissible frequency variations have zero coordinate sum. -/
def frequencyTangent (S : Type*) [Fintype S] : Submodule ℝ (Valuation S) :=
  LinearMap.ker (∑ s : S, (LinearMap.proj s : Valuation S →ₗ[ℝ] ℝ))

variable {S : Type*} [Fintype S]

@[simp] theorem mem_frequencyTangent {h : Valuation S} :
    h ∈ frequencyTangent S ↔ ∑ s, h s = 0 := by
  simp [frequencyTangent, LinearMap.mem_ker, LinearMap.sum_apply]

theorem finrank_frequencyTangent [Nonempty S] :
    Module.finrank ℝ (frequencyTangent S) = Fintype.card S - 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty S›
  let f : Valuation S →ₗ[ℝ] ℝ := ∑ s : S, LinearMap.proj s
  have hf : f ≠ 0 := by
    intro heq
    have h := DFunLike.congr_fun heq (Pi.single i (1 : ℝ))
    simp [f, LinearMap.sum_apply, Pi.single_apply] at h
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank ℝ (frequencyTangent S) + 1 = Module.finrank ℝ (Valuation S) at h
  rw [Module.finrank_pi] at h
  omega

theorem finrank_jointTangent [Nonempty S] :
    Module.finrank ℝ (Valuation S × frequencyTangent S) = 2 * Fintype.card S - 1 := by
  rw [Module.finrank_prod, Module.finrank_pi, finrank_frequencyTangent]
  have h := Fintype.card_pos (α := S)
  omega

variable [DecidableEq S]

theorem propensity_mem_positiveSimplex (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    propensity T β v ∈ positiveSimplex S :=
  ⟨propensity_pos T β v, sum_propensity T β v⟩

/-- Prediction error conditional on choosing each class. -/
def normalizedDrift (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Valuation S :=
  assessment T β v - v

theorem propensity_mul_normalizedDrift (T : ReducedTree S) (β : Sensitivity)
    (v : Valuation S) (s : S) :
    propensity T β v s * normalizedDrift T β v s =
      rewardMass T β v s - propensity T β v s * v s := by
  change propensity T β v s * (assessment T β v s - v s) = _
  rw [mul_sub, mul_comm (propensity T β v s) (assessment T β v s), assessment_mul_propensity]

/-- The joint asynchronous field in `(v,x)` coordinates. -/
def jointDrift (T : ReducedTree S) (β : Sensitivity) (z : Valuation S × Valuation S) :
    Valuation S × Valuation S :=
  (fun s => propensity T β z.1 s / z.2 s * normalizedDrift T β z.1 s,
    propensity T β z.1 - z.2)

/-- The sufficient-statistic field in `(x,y)` coordinates, evaluated with `v = y / x`. -/
def sufficientDrift (T : ReducedTree S) (β : Sensitivity) (z : Valuation S × Valuation S) :
    Valuation S × Valuation S :=
  let v := z.2 / z.1
  (propensity T β v - z.1, rewardMass T β v - z.2)

/-- Evaluating the sufficient-statistic field at `y = x * v` recovers the original valuation. -/
theorem sufficientDrift_at_weightedValuation (T : ReducedTree S) (β : Sensitivity)
    (v : Valuation S) {x : Valuation S} (hx : x ∈ positiveFrequencyDomain S) :
    sufficientDrift T β (x, x * v) = (propensity T β v - x, rewardMass T β v - x * v) := by
  have h : (x * v) / x = v := by
    funext s
    exact mul_div_cancel_left₀ (v s) ((mem_positiveFrequencyDomain.mp hx s).ne')
  change (propensity T β (x * v / x) - x, rewardMass T β (x * v / x) - x * v) = _
  rw [h]

theorem jointDrift_frequency_mem_tangent (T : ReducedTree S) (β : Sensitivity)
    {z : Valuation S × Valuation S} (hz : z ∈ jointStateDomain S) :
    (jointDrift T β z).2 ∈ frequencyTangent S := by
  rw [mem_frequencyTangent]
  change ∑ s, (propensity T β z.1 s - z.2 s) = 0
  rw [Finset.sum_sub_distrib, sum_propensity, hz.2.2, sub_self]

theorem normalizedDrift_eq_zero_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    normalizedDrift T β v = 0 ↔ IsSVE T β v :=
  sub_eq_zero.trans eq_comm

theorem jointDrift_eq_zero_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (x : PositiveSimplex S) :
    jointDrift T β (v, x.val) = 0 ↔ IsSVE T β v ∧ x.val = propensity T β v := by
  constructor
  · intro h
    have hx : propensity T β v = x.val := sub_eq_zero.mp (congrArg Prod.snd h)
    refine ⟨(normalizedDrift_eq_zero_iff T β v).mp ?_, hx.symm⟩
    funext s
    have hv := congrFun (congrArg Prod.fst h) s
    change propensity T β v s / x.val s * normalizedDrift T β v s = 0 at hv
    simpa [← hx, (propensity_pos T β v s).ne'] using hv
  · rintro ⟨hv, hx⟩
    rw [hx]
    apply Prod.ext
    · funext s
      change propensity T β v s / propensity T β v s * normalizedDrift T β v s = 0
      rw [(normalizedDrift_eq_zero_iff T β v).mpr hv]
      exact mul_zero _
    · exact sub_self _

/-- A solution of the normalized system on a given time set. -/
def IsNormalizedTrajectoryOn (T : ReducedTree S) (β : Sensitivity) (v : ℝ → Valuation S)
    (I : Set ℝ) : Prop :=
  IsIntegralCurveOn v (fun _ => normalizedDrift T β) I

/-- A solution of the joint system with historical frequency in the relative simplex interior. -/
def IsJointTrajectoryOn (T : ReducedTree S) (β : Sensitivity)
    (z : ℝ → Valuation S × Valuation S) (I : Set ℝ) : Prop :=
  Set.MapsTo z I (jointStateDomain S) ∧ IsIntegralCurveOn z (fun _ => jointDrift T β) I

/-- A solution of the sufficient-statistic system with the same frequency constraint. -/
def IsSufficientTrajectoryOn (T : ReducedTree S) (β : Sensitivity)
    (z : ℝ → Valuation S × Valuation S) (I : Set ℝ) : Prop :=
  Set.MapsTo z I (sufficientStateDomain S) ∧ IsIntegralCurveOn z (fun _ => sufficientDrift T β) I

end CQL
