module

public import CQL.Examples.Cycling
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The full parameter space on AB, BC, C

December 24, lines 5356–5427 and 6270–6278. The positive simplex on the
three menus has its relative topology. Every available incidence is free.
The coordinates of an element of Θ are ordered by menu and by class.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling.Robust

abbrev Θ := PositiveSimplex (Menu support) × (Incidence support → ℝ)

def rowAB : Menu support := ⟨ab, by decide⟩
def rowBC : Menu support := ⟨bc, by decide⟩
def rowC : Menu support := ⟨onlyC, by decide⟩

theorem sum_rows (f : Menu support → ℝ) :
    ∑ ω, f ω = f rowAB + f rowBC + f rowC := by
  rw [show (Finset.univ : Finset (Menu support)) = {rowAB, rowBC, rowC} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Perturbed case, with ε = 1/100 on AB. -/
def plus : Θ :=
  (⟨fun _ => 1/3, fun _ => by norm_num, by rw [sum_rows]; norm_num⟩, fun i =>
    if i.1.val = ab then (if i.2.val = 0 then 1/100 else 1)
    else if i.1.val = bc then (if i.2.val = 1 then -1 else 3/2)
    else -3/4)

abbrev Square := (Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)

namespace Θ

variable (θ : Θ)

def tree : ReducedTree Classes := ⟨support, (parametersEquivProd support).symm θ⟩

def a : ℝ := θ.1.val rowAB
def b : ℝ := θ.1.val rowBC
def c : ℝ := θ.1.val rowC
def u : ℝ := θ.2 ⟨rowAB, 0, by decide⟩
def v : ℝ := θ.2 ⟨rowAB, 1, by decide⟩
def w : ℝ := θ.2 ⟨rowBC, 1, by decide⟩
def z : ℝ := θ.2 ⟨rowBC, 2, by decide⟩
def t : ℝ := θ.2 ⟨rowC, 2, by decide⟩

theorem a_pos : 0 < θ.a := θ.1.property.1 _
theorem b_pos : 0 < θ.b := θ.1.property.1 _
theorem c_pos : 0 < θ.c := θ.1.property.1 _
theorem mass : θ.a + θ.b + θ.c = 1 := (sum_rows _).symm.trans θ.1.property.2

theorem payoff_table :
    payoff0 θ.tree ab = ![θ.u, θ.v, 0] ∧
    payoff0 θ.tree bc = ![0, θ.w, θ.z] ∧
    payoff0 θ.tree onlyC = ![0, 0, θ.t] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext s <;> fin_cases s
  all_goals first
    | rw [payoff0_of_notMem _ _ (by decide)]; rfl
    | rw [payoff0_of_mem _ (by change _ ∈ support.menus; decide) (by decide)]
      rfl

/-- B's filtered shares at the two binary rows, measured in all dates. -/
def X (q : ℝ) : ℝ := θ.a * (1-q)
def Y (r : ℝ) : ℝ := θ.b * (1-r)

def freq (p : ℝ × ℝ) : Valuation Classes :=
  ![θ.a * p.1, θ.X p.1 + θ.Y p.2, θ.c + θ.b * p.2]

def weighted (p : ℝ × ℝ) : Valuation Classes :=
  ![θ.a * θ.u * p.1, θ.v * θ.X p.1 + θ.w * θ.Y p.2, θ.c * θ.t + θ.b * θ.z * p.2]

def B (q r : ℝ) : ℝ := (θ.v * θ.X q + θ.w * θ.Y r) / (θ.X q + θ.Y r)

def C (r : ℝ) : ℝ := (θ.c * θ.t + θ.b * θ.z * r) / (θ.c + θ.b * r)

def values (p : ℝ × ℝ) : Valuation Classes := ![θ.u, θ.B p.1 p.2, θ.C p.2]

/-- The actual two-coordinate field on the invariant plane. -/
def field (β : Sensitivity) (p : ℝ × ℝ) : ℝ × ℝ := shares β (θ.values p) - p

theorem X_pos {q : ℝ} (hq : q < 1) : 0 < θ.X q := mul_pos θ.a_pos (sub_pos.mpr hq)

theorem Y_pos {r : ℝ} (hr : r < 1) : 0 < θ.Y r := mul_pos θ.b_pos (sub_pos.mpr hr)

theorem freq_pos {p : ℝ × ℝ} (hp : p ∈ Square) (s : Classes) : 0 < θ.freq p s := by
  fin_cases s
  · exact mul_pos θ.a_pos hp.1.1
  · exact add_pos (θ.X_pos hp.1.2) (θ.Y_pos hp.2.2)
  · exact add_pos θ.c_pos (mul_pos θ.b_pos hp.2.1)

theorem values_eq {p : ℝ × ℝ} (hp : p ∈ Square) :
    θ.values p = fun s => θ.weighted p s / θ.freq p s := by
  funext s
  fin_cases s
  · change θ.u = θ.a * θ.u * p.1 / (θ.a * p.1)
    rw [eq_div_iff (mul_pos θ.a_pos hp.1.1).ne']
    ring
  · rfl
  · rfl

theorem propensity_eq (β : Sensitivity) (V : Valuation Classes) :
    propensity θ.tree β V = θ.freq (shares β V) := by
  obtain ⟨hab, hbc, hc⟩ := logit_rows β V
  funext s
  rw [propensity, selectionMass_eq_sum_univ]
  change ∑ ω : Menu support, θ.1.val ω * logit β V ω.val s = _
  rw [sum_rows]
  change θ.a * logit β V ab s + θ.b * logit β V bc s + θ.c * logit β V onlyC s = _
  rw [hab, hbc, hc]
  fin_cases s <;> dsimp [freq, X, Y] <;> ring

theorem rewardMass_eq (β : Sensitivity) (V : Valuation Classes) :
    rewardMass θ.tree β V = θ.weighted (shares β V) := by
  obtain ⟨hab, hbc, hc⟩ := logit_rows β V
  obtain ⟨uab, ubc, uc⟩ := θ.payoff_table
  funext s
  rw [rewardMass, profileRewardMass_eq_sum_univ]
  change ∑ ω : Menu support, θ.1.val ω * logit β V ω.val s * payoff0 θ.tree ω.val s = _
  rw [sum_rows]
  change θ.a * logit β V ab s * payoff0 θ.tree ab s +
    θ.b * logit β V bc s * payoff0 θ.tree bc s +
    θ.c * logit β V onlyC s * payoff0 θ.tree onlyC s = _
  rw [hab, hbc, hc, uab, ubc, uc]
  fin_cases s <;> dsimp [weighted, X, Y] <;> ring

theorem assessment_eq (β : Sensitivity) (V : Valuation Classes) :
    assessment θ.tree β V = θ.values (shares β V) := by
  rw [θ.values_eq (shares_mem β V)]
  unfold assessment
  rw [θ.propensity_eq, θ.rewardMass_eq]

theorem sve_iff (β : Sensitivity) (V : Valuation Classes) :
    IsSVE θ.tree β V ↔ V = θ.values (shares β V) := by
  rw [IsSVE, θ.assessment_eq]

theorem field_eq_zero_iff (β : Sensitivity) (p : ℝ × ℝ) :
    θ.field β p = 0 ↔ shares β (θ.values p) = p := sub_eq_zero

theorem sve_of_zero {β : Sensitivity} {p : ℝ × ℝ} (hp : θ.field β p = 0) :
    IsSVE θ.tree β (θ.values p) := by
  rw [θ.sve_iff, (θ.field_eq_zero_iff β p).mp hp]

theorem zero_of_sve {β : Sensitivity} {V : Valuation Classes} (h : IsSVE θ.tree β V) :
    θ.field β (shares β V) = 0 := by
  rw [θ.field_eq_zero_iff, ← (θ.sve_iff β V).mp h]

end Θ

end CQL.Cycling.Robust
