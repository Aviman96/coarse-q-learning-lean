module

public import CQL.WitnessJets.Payoffs
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor estimates for a group of three menus

December 24, Appendix B.1, lines 3205–3224. The geometric expansion of
each reciprocal has an explicit cubic remainder. We combine this with
the exponential series, keeping the error uniform over the norm ball.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Real
open scoped Topology
namespace CQL.WitnessJets

private theorem term_cubic (p : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun h => p / (a + h) -
      (p / a + -p / a^2 * h + (2*p / a^3) / 2 * h^2)) =O[𝓝 0] (fun h : ℝ => h^3) := by
  have hc : ContinuousAt (fun h : ℝ => -p / (a^3 * (a + h))) 0 :=
    continuousAt_const.div (by fun_prop) (by dsimp; positivity)
  have ho := isBigO_const_of_tendsto hc.tendsto (one_ne_zero : (1 : ℝ) ≠ 0)
  refine (ho.mul (isBigO_refl (fun h : ℝ => h^3) (𝓝 0))).congr' ?_ ?_
  · filter_upwards [lt_mem_nhds (neg_neg_of_pos ha)] with h hh
    have hh' : 0 < a + h := by rw [add_comm]; exact neg_lt_iff_pos_add.mp hh
    field_simp
    ring
  · exact Eventually.of_forall fun _ => one_mul _

/-- The order-three bound is valid also at zero increment. -/
theorem B_cubic (p : Fin 3 → ℝ) {u : ℝ} (hu : 0 < u) :
    (fun h => B p (u + h) -
      (B p u + deriv (B p) u * h + deriv (deriv (B p)) u / 2 * h^2))
    =O[𝓝 0] (fun h : ℝ => h^3) := by
  rw [(deriv_B_hasDerivAt _ hu).deriv, (B_hasDerivAt _ hu).deriv]
  have hs := IsBigO.fun_sum (s := Finset.univ) fun j : Fin 3 => fun _ =>
    term_cubic (p j) (by positivity : 0 < u + ((j.val : ℝ) + 1))
  refine hs.congr_left fun h => ?_
  simp only [B, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.sum_div, add_right_comm u h]

theorem A_quadratic {u : ℝ} (hu : 0 < u) :
    (fun h => A (u + h) - (A u + deriv A u * h)) =O[𝓝 0] (fun h : ℝ => h^2) := by
  have h₃ : (fun h => A (u + h) -
      (A u + deriv A u * h + deriv (deriv A) u / 2 * h^2))
      =O[𝓝 0] (fun h : ℝ => h^3) := B_cubic (fun _ => 1) hu
  have h₂ := h₃.trans (isLittleO_pow_pow (by decide : 2 < 3)).isBigO
  have hq := (isBigO_refl (fun h : ℝ => h^2) (𝓝 0)).const_mul_left (deriv (deriv A) u / 2)
  exact (h₂.add hq).congr_left fun _ => by ring

variable {E : Type*} [NormedAddCommGroup E]

/-- Joint estimates on an exponential sum f with value u, linear part l
and quadratic part q. The norm on E is arbitrary. -/
private structure Expansion (f : E → ℝ) (u : ℝ) (l q : E → ℝ) : Prop where
  linear : l =O[𝓝 0] (fun z => ‖z‖)
  shift : (fun z => f z - u) =O[𝓝 0] (fun z => ‖z‖)
  first : (fun z => f z - (u + l z)) =O[𝓝 0] (fun z => ‖z‖^2)
  second : (fun z => f z - (u + l z + q z)) =O[𝓝 0] (fun z => ‖z‖^3)

private theorem exp_expansion {v : E → ℝ} (hv : v =O[𝓝 0] (fun z => ‖z‖)) :
    Expansion (fun z => exp (v z)) 1 v (fun z => (v z)^2/2) := by
  have h (n : ℕ) := ((Real.exp_sub_sum_range_isBigO_pow n).comp_tendsto
    (hv.trans_tendsto tendsto_norm_zero)).trans (hv.pow n)
  refine ⟨hv, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using h 1
  · simpa [Function.comp_def, Finset.sum_range_succ] using h 2
  · simpa [Function.comp_def, Finset.sum_range_succ, Nat.factorial] using h 3

private theorem Expansion.add {f g l m q r : E → ℝ} {u w : ℝ}
    (hf : Expansion f u l q) (hg : Expansion g w m r) :
    Expansion (fun z => f z + g z) (u + w) (fun z => l z + m z) (fun z => q z + r z) :=
  ⟨hf.linear.add hg.linear,
    (hf.shift.add hg.shift).congr_left fun _ => by ring,
    (hf.first.add hg.first).congr_left fun _ => by ring,
    (hf.second.add hg.second).congr_left fun _ => by ring⟩

private theorem Expansion.group {f l q v : E → ℝ} {u : ℝ}
    (hf : Expansion f u l q) (hu : 0 < u) (hv : v =O[𝓝 0] (fun z => ‖z‖))
    (p : Fin 3 → ℝ) :
    (fun z => (v z * A (f z) - B p (f z)) -
      (v z * (A u + deriv A u * l z) -
        (B p u + deriv (B p) u * (l z + q z) + deriv (deriv (B p)) u / 2 * (l z)^2)))
    =O[𝓝 0] (fun z => ‖z‖^3) := by
  have ht := hf.shift.trans_tendsto tendsto_norm_zero
  have hA := ((A_quadratic hu).comp_tendsto ht).trans (hf.shift.pow 2)
  have hB := ((B_cubic p hu).comp_tendsto ht).trans (hf.shift.pow 3)
  have ha := (hv.mul (hA.add (hf.first.const_mul_left (deriv A u)))).congr_right
    (g₂ := fun z => ‖z‖^3) fun _ => by ring
  have hs := (hf.first.mul (hf.shift.add hf.linear)).congr_right
    (g₂ := fun z => ‖z‖^3) fun _ => by ring
  have hb := (hB.add (hf.second.const_mul_left (deriv (B p) u))).add
    (hs.const_mul_left (deriv (deriv (B p)) u / 2))
  refine (ha.sub hb).congr_left fun z => ?_
  simp only [Function.comp_apply, add_sub_cancel]
  ring

/-- Singleton groups use the second-order term of the exponential. -/
theorem singleton_cubic {v : E → ℝ} (hv : v =O[𝓝 0] (fun z => ‖z‖))
    (p : Fin 3 → ℝ) :
    (fun z => (v z * A (exp (v z)) - B p (exp (v z))) -
      (v z * (A 1 + deriv A 1 * v z) -
        (B p 1 + deriv (B p) 1 * (v z + (v z)^2 / 2) +
          deriv (deriv (B p)) 1 / 2 * (v z)^2)))
    =O[𝓝 0] (fun z => ‖z‖^3) :=
  (exp_expansion hv).group zero_lt_one hv p

/-- In a two-class group only the linear displacement enters the B term
when the payoff jet has zero constant and zero slope at 2. -/
theorem pair_cubic {t x v : E → ℝ} (ht : t =O[𝓝 0] (fun z => ‖z‖))
    (hx : x =O[𝓝 0] (fun z => ‖z‖)) (hv : v =O[𝓝 0] (fun z => ‖z‖))
    (p : Fin 3 → ℝ) (hp : B p 2 = 0) (hd : deriv (B p) 2 = 0) :
    (fun z => (v z * A (exp (t z) + exp (x z)) - B p (exp (t z) + exp (x z))) -
      (v z * (A 2 + k * (t z + x z)) -
        deriv (deriv (B p)) 2 / 2 * (t z + x z)^2))
    =O[𝓝 0] (fun z => ‖z‖^3) := by
  have h := ((exp_expansion ht).add (exp_expansion hx)).group (by norm_num) hv p
  simpa only [one_add_one_eq_two, hp, hd, zero_mul, zero_add, k] using h

end CQL.WitnessJets
