module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing the payoff data of the higher-corank witness

December 24, Appendix B.1, lines 3194–3220. The three menu labels are
the reals 1, 2 and 3. The interpolating payoff vector is fixed before
taking derivatives in the argument of the rational function.
-/

@[expose] public section
noncomputable section

open scoped Topology
namespace CQL.WitnessJets

/-- The factor denoted by A₀ in the rescaled equations. -/
def A (u : ℝ) : ℝ := ∑ j : Fin 3, 1 / (u + ((j.val : ℝ) + 1))

/-- The payoff contribution for one class in one group of three menus. -/
def B (p : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin 3, p j / (u + ((j.val : ℝ) + 1))

@[simp] theorem B_zero (u : ℝ) : B 0 u = 0 := by simp [B]

theorem B_hasDerivAt (p : Fin 3 → ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (B p) (∑ j : Fin 3, -p j / (u + ((j.val : ℝ) + 1)) ^ 2) u := by
  apply HasDerivAt.fun_sum (A := fun j x => p j / (x + ((j.val : ℝ) + 1)))
  intro j _
  simpa using (hasDerivAt_const u (p j)).fun_div
    ((hasDerivAt_id' u).add_const ((j.val : ℝ) + 1)) (by dsimp; positivity)

theorem deriv_B_hasDerivAt (p : Fin 3 → ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (B p)) (∑ j : Fin 3, 2 * p j / (u + ((j.val : ℝ) + 1)) ^ 3) u := by
  have hd : HasDerivAt (fun x : ℝ => ∑ j : Fin 3, -p j / (x + ((j.val : ℝ) + 1)) ^ 2)
      (∑ j : Fin 3, 2 * p j / (u + ((j.val : ℝ) + 1)) ^ 3) u := by
    apply HasDerivAt.fun_sum (A := fun j x => -p j / (x + ((j.val : ℝ) + 1)) ^ 2)
    intro j _
    convert (hasDerivAt_const u (-p j)).fun_div
      (((hasDerivAt_id' u).add_const ((j.val : ℝ) + 1)).pow 2) (by dsimp; positivity) using 1
    dsimp
    field_simp
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with x hx using (B_hasDerivAt p hx).deriv

/-- Inverse of the three scaled moment equations for the value, slope and curvature. -/
def interpolate (u v d s : ℝ) : Fin 3 → ℝ :=
  ![(u + 1) ^ 3 / 2 * (v + (2*u + 5)*d + (u+2)*(u+3)*s/2),
    -(u + 2) ^ 3 * (v + (2*u + 4)*d + (u+1)*(u+3)*s/2),
    (u + 3) ^ 3 / 2 * (v + (2*u + 3)*d + (u+1)*(u+2)*s/2)]

theorem interpolate_spec {u : ℝ} (hu : 0 < u) (v d s : ℝ) :
    B (interpolate u v d s) u = v ∧
    deriv (B (interpolate u v d s)) u = d ∧
    deriv (deriv (B (interpolate u v d s))) u = s := by
  rw [(deriv_B_hasDerivAt _ hu).deriv, (B_hasDerivAt _ hu).deriv]
  norm_num [B, Fin.sum_univ_three, interpolate]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Any real jet at a prescribed positive argument is realized by a single payoff vector. -/
theorem exists_payoffs {u : ℝ} (hu : 0 < u) (v d s : ℝ) :
    ∃ p : Fin 3 → ℝ, B p u = v ∧ deriv (B p) u = d ∧ deriv (deriv (B p)) u = s :=
  ⟨interpolate u v d s, interpolate_spec hu v d s⟩

def k : ℝ := deriv A 2

theorem k_neg : k < 0 := by
  change deriv (B (fun _ => 1)) 2 < 0
  rw [(B_hasDerivAt _ (by norm_num : (0 : ℝ) < 2)).deriv]
  norm_num [Fin.sum_univ_three]

/-- T receives the same payoff table in both groups TX and TY. -/
def payPair : Fin 3 → ℝ := interpolate 2 0 0 2

/-- The payoff table of T in its singleton group. -/
def payT : Fin 3 → ℝ :=
  interpolate 1 0 (A 1 + 2 * A 2) (2 * (deriv A 1 + 2 * k - 3) - (A 1 + 2 * A 2))

/-- The common singleton payoff table of X and Y. Both receive zero in their pair group. -/
def payX : Fin 3 → ℝ :=
  interpolate 1 0 (A 1 + A 2) (2 * (deriv A 1 + k) - (A 1 + A 2))

theorem payPair_spec :
    B payPair 2 = 0 ∧ deriv (B payPair) 2 = 0 ∧ deriv (deriv (B payPair)) 2 = 2 :=
  interpolate_spec (by norm_num : (0 : ℝ) < 2) 0 0 2

theorem payT_spec :
    B payT 1 = 0 ∧ deriv (B payT) 1 = A 1 + 2 * A 2 ∧
    deriv (deriv (B payT)) 1 = 2 * (deriv A 1 + 2 * k - 3) - (A 1 + 2 * A 2) :=
  interpolate_spec zero_lt_one _ _ _

theorem payX_spec :
    B payX 1 = 0 ∧ deriv (B payX) 1 = A 1 + A 2 ∧
    deriv (deriv (B payX)) 1 = 2 * (deriv A 1 + k) - (A 1 + A 2) :=
  interpolate_spec zero_lt_one _ _ _

end CQL.WitnessJets
