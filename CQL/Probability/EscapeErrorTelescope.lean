module

public import CQL.Probability.EscapePathStep
public import CQL.Examples.RobustEscapePlane
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Exact calendar identity for the three historical discrepancies

December 24, E.2(iii), equations (E.15)–(E.16) and the affine martingale
argument at lines 5327–5334. The retained prior mass is included at date
zero. These identities hold pathwise, before any use of moment bounds.
-/

@[expose] public section
noncomputable section

namespace CQL.Cycling.Robust
open Probability

namespace Θ

variable (θ : Θ)

/-- The three affine discrepancies in historical (x,y) coordinates. -/
def escapeDiscrepancy (z : State) : Valuation Classes :=
  z.2 - θ.weighted (θ.escapeFilter z)

/-- Linear part of the affine error. First read the frequency variation,
then subtract the corresponding variation of the plane's reward coordinate. -/
def escapeErrorLinear : State →L[ℝ] Valuation Classes :=
  let xx := ContinuousLinearMap.fst ℝ (Valuation Classes) (Valuation Classes)
  let yy := ContinuousLinearMap.snd ℝ (Valuation Classes) (Valuation Classes)
  let read (i : Classes) : State →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (φ := fun _ : Classes => ℝ) i).comp xx
  let L := (θ.a⁻¹ • read 0).prod (θ.b⁻¹ • read 2)
  yy - yy.comp (θ.escapeLift.comp L)

theorem escapeDiscrepancy_sub (z w : State) :
    θ.escapeDiscrepancy z - θ.escapeDiscrepancy w = θ.escapeErrorLinear (z-w) := by
  have he := congrArg Prod.snd (θ.escapePoint_sub (θ.escapeFilter z) (θ.escapeFilter w))
  change θ.weighted (θ.escapeFilter z) - θ.weighted (θ.escapeFilter w) =
    (θ.escapeLift (θ.escapeFilter z - θ.escapeFilter w)).2 at he
  have hl : θ.escapeFilter z - θ.escapeFilter w =
      (θ.a⁻¹ * (z.1 0 - w.1 0), θ.b⁻¹ * (z.1 2 - w.1 2)) := by
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, escapeFilter, div_eq_mul_inv] <;> ring
  rw [hl] at he
  change (z.2 - θ.weighted (θ.escapeFilter z)) - (w.2 - θ.weighted (θ.escapeFilter w)) =
    (z.2 - w.2) - (θ.escapeLift (θ.a⁻¹ * (z.1 0 - w.1 0), θ.b⁻¹ * (z.1 2 - w.1 2))).2
  rw [← he]
  abel

theorem escapeDiscrepancy_point (p : ℝ × ℝ) :
    θ.escapeDiscrepancy (θ.escapePoint p) = 0 := by
  rw [escapeDiscrepancy, θ.escapeFilter_point]
  exact sub_self _

theorem continuous_escapeDiscrepancy : Continuous θ.escapeDiscrepancy := by
  have he : θ.escapeDiscrepancy = fun z =>
      θ.escapeErrorLinear (z - 0) + θ.escapeDiscrepancy 0 := by
    funext z
    exact sub_eq_iff_eq_add.mp (θ.escapeDiscrepancy_sub z 0)
  rw [he]
  exact (θ.escapeErrorLinear.continuous.comp (continuous_id.sub continuous_const)).add
    continuous_const

theorem continuous_escapeError : Continuous θ.escapeError :=
  θ.continuous_escapeDiscrepancy.norm

/-- After multiplying by the new calendar denominator, the update adds
only the linear image of the centered innovation. -/
theorem escapeDiscrepancy_step (z u : State) (p : ℝ × ℝ) {a : ℝ} (ha : 0 < a) :
    (a+1) • θ.escapeDiscrepancy
      (z + (1 / (a+1)) • (θ.escapePoint p + u - z)) =
    a • θ.escapeDiscrepancy z + θ.escapeErrorLinear u := by
  have hu : θ.escapeErrorLinear (θ.escapePoint p + u - z) =
      θ.escapeErrorLinear u - θ.escapeDiscrepancy z := by
    rw [add_sub_right_comm, map_add, ← θ.escapeDiscrepancy_sub,
      θ.escapeDiscrepancy_point, zero_sub, add_comm, sub_eq_add_neg]
  have he := θ.escapeDiscrepancy_sub
    (z + (1 / (a+1)) • (θ.escapePoint p + u - z)) z
  rw [add_sub_cancel_left, map_smul, hu] at he
  rw [sub_eq_iff_eq_add.mp he, smul_add, smul_smul,
    mul_one_div_cancel (show a+1 ≠ 0 from (add_pos ha zero_lt_one).ne'),
    one_smul, add_smul, one_smul]
  abel

end Θ

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes}
  {θ : Θ} (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)

theorem escapeState_zero (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes)
    (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S) (x y : Ω) :
    escapeState D e X κ v₀ 0 x = escapeState D e X κ v₀ 0 y := by
  have he : retainedFrequency D κ X 0 x = retainedFrequency D κ X 0 y := by
    funext s
    simp [retainedFrequency, visitsBefore]
  simp only [escapeState, jointObservationState, he]
  rfl

/-- Affine martingale identity for any physical relabeling, including
dates before every retained class has received a realized visit. -/
theorem escapeDiscrepancy_telescope (ht : TableRelabel D.reducedTree θ.tree e)
    (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) (n : ℕ) (x : Ω) :
    let χ := priorMass (retainedPrior D κ)
    (χ+n) • θ.escapeDiscrepancy (escapeState D e X κ v₀ n x) =
      χ • θ.escapeDiscrepancy (escapeState D e X κ v₀ 0 x) +
        θ.escapeErrorLinear (∑ k ∈ Finset.range n, escapeNoise D e X β κ v₀ k x) := by
  let := D.reducedSupport.nonempty_class
  intro χ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [escapeState_step, escapeDraw_eq ht X β κ v₀, Nat.cast_succ, ← add_assoc,
      Finset.sum_range_succ, map_add, ← add_assoc, ← ih]
    exact θ.escapeDiscrepancy_step _ _ (shares β (retainedValue D X κ v₀ n x ∘ e.symm))
      (priorMass_add_time_pos (retainedPrior D κ) n)

end CQL.Cycling.Robust
