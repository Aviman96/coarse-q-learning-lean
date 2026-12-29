module

public import CQL.Examples.ExtraCycleTree
public import CQL.Equilibrium.Derivatives
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tied-valuation Jacobian of the three-class cyclic examples

December 24, E.7–E.8, physical pp. 104–105, lines 5873–5977.
We compute the off-diagonal derivatives from supported incidences and
use translation invariance only to recover the diagonal.
-/

@[expose] public section
noncomputable section

namespace CQL.ExtraCycle

variable (p : Law) (z h : ℝ) (β : Sensitivity) (t : ℝ)

theorem prize_AB (s : Fin 3) : prize z h AB s = if s = 0 then -1 else 1 := by
  simp [prize, show AB.card = 2 by decide]

theorem prize_BC (s : Fin 3) : prize z h BC s = if s = 1 then -1 else 1 := by
  simp [prize, show BC.card = 2 by decide, show BC ≠ AB by decide]

theorem prize_AC (s : Fin 3) : prize z h AC s = if s = 2 then -1 else 1 := by
  simp [prize, show AC.card = 2 by decide, show AC ≠ AB by decide, show AC ≠ BC by decide]

theorem prize_singleton (s r : Fin 3) : prize z h {s} r = z := by simp [prize]

theorem prize_ABC (s : Fin 3) : prize z h ABC s = h := by simp [prize, ABC]

/-- (E.27), expressed using the actual payoff on all six available binary incidences. -/
def BinaryTable (T : ReducedTree (Fin 3)) : Prop :=
  payoff0 T AB 0 = -1 ∧ payoff0 T AB 1 = 1 ∧
  payoff0 T BC 1 = -1 ∧ payoff0 T BC 2 = 1 ∧
  payoff0 T AC 0 = 1 ∧ payoff0 T AC 2 = -1

theorem binary_table (ha : 0 < p.a) : BinaryTable (tree p z h) := by
  have ha₁ : AB ∈ (support p).menus := by
    simpa [mem_support, weight, show AB.card = 2 by decide] using ha
  have ha₂ : BC ∈ (support p).menus := by
    simpa [mem_support, weight, show BC.card = 2 by decide] using ha
  have ha₃ : AC ∈ (support p).menus := by
    simpa [mem_support, weight, show AC.card = 2 by decide] using ha
  unfold BinaryTable
  rw [payoff_tree p z h ha₁ (by decide : (0 : Fin 3) ∈ AB),
    payoff_tree p z h ha₁ (by decide : (1 : Fin 3) ∈ AB),
    payoff_tree p z h ha₂ (by decide : (1 : Fin 3) ∈ BC),
    payoff_tree p z h ha₂ (by decide : (2 : Fin 3) ∈ BC),
    payoff_tree p z h ha₃ (by decide : (0 : Fin 3) ∈ AC),
    payoff_tree p z h ha₃ (by decide : (2 : Fin 3) ∈ AC)]
  norm_num [prize_AB, prize_BC, prize_AC]

theorem singleton_table : BinaryTable (singletonTree z) ∧
    ∀ s, payoff0 (singletonTree z) {s} s = z := by
  refine ⟨binary_table singletonLaw z 0 (by norm_num [singletonLaw]), fun s => ?_⟩
  have hs : {s} ∈ (support singletonLaw).menus := by norm_num [mem_support, weight, singletonLaw]
  exact (payoff_tree singletonLaw z 0 hs (Finset.mem_singleton_self s)).trans (prize_singleton _ _ _ _)

theorem ternary_table : BinaryTable (ternaryTree h) ∧
    (∀ s, payoff0 (ternaryTree h) ABC s = h) ∧ (∀ s, {s} ∉ (ternaryTree h).support.menus) := by
  have hω : ABC ∈ (support ternaryLaw).menus := by norm_num [mem_support, weight, ternaryLaw, ABC]
  refine ⟨binary_table ternaryLaw 0 h (by norm_num [ternaryLaw]), fun s => ?_, fun s => ?_⟩
  · exact (payoff_tree ternaryLaw 0 h hω (Finset.mem_univ s)).trans (prize_ABC _ _ _)
  · change {s} ∉ (support ternaryLaw).menus
    norm_num [mem_support, weight, ternaryLaw]

theorem tied_choice (ω : Finset (Fin 3)) (s : Fin 3) :
    logit β (fun _ => t) ω s = if s ∈ ω then 1 / (ω.card : ℝ) else 0 := by
  simpa [logit, logitDenom] using logit_add_const β (fun _ => 0) t ω s

/-- Zero contributions off the focal class's menus let us sum all seven types, also
when some of those menus are absent from the model. -/
theorem sum_focal (s : Fin 3) (F : Finset (Fin 3) → ℝ) :
    ∑ ω ∈ menusFor (support p) s, weight p ω.val * (logit β (fun _ => t) ω.val s * F ω.val) =
      p.a * (logit β (fun _ => t) AB s * F AB + logit β (fun _ => t) BC s * F BC +
        logit β (fun _ => t) AC s * F AC) + p.b * F {s} + p.c / 3 * F ABC := by
  calc
    _ = ∑ ω : Menu (support p), weight p ω.val * (logit β (fun _ => t) ω.val s * F ω.val) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro ω _ hω
      simp [show s ∉ ω.val from mt mem_menusFor.mpr hω]
    _ = _ := by
      rw [sum_support p (fun ω => logit β (fun _ => t) ω s * F ω)]
      fin_cases s <;> norm_num [tied_choice, ABC] <;> ring

/-- Ex ante stationary visit shares in the three-class examples. -/
def shares : Valuation (Fin 3) := fun _ => 1 / 3

theorem propensity_formula (s : Fin 3) :
    propensity (tree p z h) β (fun _ => t) s = p.a + p.b + p.c / 3 := by
  change (∑ ω ∈ menusFor (support p) s, weight p ω.val * logit β (fun _ => t) ω.val s) = _
  have hs := sum_focal p β t s (fun _ => 1)
  simp only [mul_one] at hs
  rw [hs]
  fin_cases s <;> norm_num [tied_choice, AB, BC, AC]

theorem tied_propensity : propensity (tree p z h) β (fun _ => t) = shares := by
  funext s
  rw [propensity_formula]
  change _ = 1 / 3
  linarith [p.total]

theorem tied_reward (s : Fin 3) :
    rewardMass (tree p z h) β (fun _ => t) s = p.b * z + p.c * h / 3 := by
  calc
    _ = ∑ ω ∈ menusFor (support p) s, weight p ω.val *
        (logit β (fun _ => t) ω.val s * prize z h ω.val s) := by
      change (∑ ω ∈ menusFor (support p) s, weight p ω.val * logit β (fun _ => t) ω.val s *
        payoff0 (tree p z h) ω.val s) = _
      apply Finset.sum_congr rfl
      intro ω hω
      rw [payoff_tree p z h ω.property (mem_menusFor.mp hω)]
      exact mul_assoc _ _ _
    _ = _ := by
      rw [sum_focal p β t s (fun ω => prize z h ω s), prize_AB, prize_BC, prize_AC,
        prize_singleton, prize_ABC]
      fin_cases s <;> norm_num [tied_choice, AB, BC, AC] <;> ring

def value : ℝ := 3 * p.b * z + p.c * h

theorem tied_assessment : assessment (tree p z h) β (fun _ => t) = fun _ => value p z h := by
  funext s
  rw [assessment, tied_reward, tied_propensity]
  unfold value shares
  ring

theorem singleton_value : value singletonLaw z 0 = z / 2 := by
  change 3 * (1/6) * z + 0 * 0 = z / 2
  ring

theorem ternary_value : value ternaryLaw 0 h = h / 4 := by
  change 3 * 0 * 0 + (1/4) * h = h / 4
  ring

theorem singleton_assessment : assessment (singletonTree z) β (fun _ => t) = fun _ => z / 2 := by
  rw [singletonTree, tied_assessment, singleton_value]

theorem ternary_assessment : assessment (ternaryTree h) β (fun _ => t) = fun _ => h / 4 := by
  rw [ternaryTree, tied_assessment, ternary_value]

/-- Explicitly include stationarity in both original fields and joint admissibility. -/
def Stationary (T : ReducedTree (Fin 3)) (b : Sensitivity) (v : Valuation (Fin 3)) : Prop :=
  IsSVE T b v ∧ propensity T b v = shares ∧ (v, shares) ∈ jointStateDomain (Fin 3) ∧
  normalizedDrift T b v = 0 ∧ jointDrift T b (v, shares) = 0

theorem stationary : Stationary (tree p z h) β (fun _ => value p z h) := by
  let T := tree p z h
  let v : Valuation (Fin 3) := fun _ => value p z h
  have hv : IsSVE T β v := (tied_assessment p z h β _).symm
  have hx : propensity T β v = shares := tied_propensity p z h β _
  have hs : shares ∈ positiveSimplex (Fin 3) := hx ▸ propensity_mem_positiveSimplex T β v
  exact ⟨hv, hx, ⟨Set.mem_univ _, hs⟩, (normalizedDrift_eq_zero_iff T β v).mpr hv,
    (jointDrift_eq_zero_iff T β v ⟨shares, hs⟩).mpr ⟨hv, hx.symm⟩⟩

theorem singleton_equilibrium : Stationary (singletonTree z) β (fun _ => z / 2) := by
  rw [singletonTree, ← singleton_value]
  exact stationary _ _ _ _

theorem ternary_equilibrium : Stationary (ternaryTree h) β (fun _ => h / 4) := by
  rw [ternaryTree, ← ternary_value]
  exact stationary _ _ _ _


def kappa : ℝ := 3 * (β : ℝ) * (p.a * value p z h / 4 + p.c * (value p z h - h) / 9)
def skew : ℝ := 3 * p.a * (β : ℝ) / 4

def jac (k l : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2*k, k+l, k-l; k-l, -2*k, k+l; k+l, k-l, -2*k]

/-- On each distinct pair the common binary contributes a signed term and
the full menu contributes the same term for all pairs. -/
theorem cross_partial (s r : Fin 3) (hne : s ≠ r) :
    fderiv ℝ (assessment (tree p z h) β) (fun _ => t) (Pi.single r 1) s =
      jac (kappa p z h β) (skew p β) s r := by
  let F (ω : Finset (Fin 3)) := logit β (fun _ => t) ω r * (value p z h - prize z h ω s)
  rw [assessment_partial_eq_sum, tied_assessment, tied_propensity]
  have hsum : (∑ ω ∈ menusFor (tree p z h).support s,
      (tree p z h).parameters.mass ω * logit β (fun _ => t) ω.val s *
        logit β (fun _ => t) ω.val r * (value p z h - payoff0 (tree p z h) ω.val s)) =
      ∑ ω ∈ menusFor (support p) s, weight p ω.val * (logit β (fun _ => t) ω.val s * F ω.val) := by
    apply Finset.sum_congr rfl
    intro ω hω
    rw [payoff_tree p z h ω.property (mem_menusFor.mp hω), mul_assoc, mul_assoc]
    rfl
  rw [hsum, sum_focal p β t s F]
  dsimp only [F]
  rw [prize_AB, prize_BC, prize_AC, prize_ABC, logit_singleton, ite_eq_right hne.symm, zero_mul]
  fin_cases s <;> fin_cases r <;> first | exact (hne rfl).elim |
    (norm_num [shares, tied_choice, AB, BC, AC, ABC, jac, kappa, skew]; ring)

private theorem jac_row (k l : ℝ) (s : Fin 3) : ∑ r, jac k l s r = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases s <;> simp [jac] <;> ring

/-- All nine entries of the actual assessment derivative, at *any* common score. -/
theorem tied_derivative :
    LinearMap.toMatrix' (fderiv ℝ (assessment (tree p z h) β) (fun _ => t)).toLinearMap =
      jac (kappa p z h β) (skew p β) := by
  ext s r
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (assessment (tree p z h) β) (fun _ => t) (Pi.single r 1) s = _
  by_cases hne : s = r
  · subst r
    have hs := sum_assessment_partial (tree p z h) β (fun _ => t) s
    have hj := jac_row (kappa p z h β) (skew p β) s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hs hj
    have he : (∑ r ∈ Finset.univ.erase s,
        fderiv ℝ (assessment (tree p z h) β) (fun _ => t) (Pi.single r 1) s) =
        ∑ r ∈ Finset.univ.erase s, jac (kappa p z h β) (skew p β) s r :=
      Finset.sum_congr rfl fun r hr => cross_partial p z h β t s r (Finset.mem_erase.mp hr).1.symm
    rw [he] at hs
    exact add_right_cancel (hs.trans hj.symm)
  · exact cross_partial p z h β t s r hne

theorem singleton_coefficients :
    kappa singletonLaw z 0 β = z * (β : ℝ) / 16 ∧ skew singletonLaw β = (β : ℝ) / 8 := by
  rw [kappa, singleton_value, skew]
  constructor <;> norm_num [singletonLaw] <;> ring

theorem ternary_coefficients :
    kappa ternaryLaw 0 h β = -h * (β : ℝ) / 64 ∧ skew ternaryLaw β = 3 * (β : ℝ) / 16 := by
  rw [kappa, ternary_value, skew]
  constructor <;> norm_num [ternaryLaw] <;> ring

theorem singleton_derivative :
    LinearMap.toMatrix' (fderiv ℝ (assessment (singletonTree z) β) (fun _ => t)).toLinearMap =
      jac (z * (β : ℝ) / 16) ((β : ℝ) / 8) := by
  rw [singletonTree, tied_derivative, (singleton_coefficients z β).1, (singleton_coefficients z β).2]

theorem ternary_derivative :
    LinearMap.toMatrix' (fderiv ℝ (assessment (ternaryTree h) β) (fun _ => t)).toLinearMap =
      jac (-h * (β : ℝ) / 64) (3 * (β : ℝ) / 16) := by
  rw [ternaryTree, tied_derivative, (ternary_coefficients h β).1, (ternary_coefficients h β).2]

end CQL.ExtraCycle
