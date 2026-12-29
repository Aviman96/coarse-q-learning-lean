module

public import CQL.Examples.RobustFocus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sufficient-statistic escape coordinates for the AB, BC, C tree

December 24, (E.14)–(E.19) and A.10, lines 2553–2583. States in
this file have order (x,y). The conditional means use the five actual
incidence payoffs. The mass-one identity is used only when recovering
the middle historical frequency.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling.Robust

/-- Binary shares evaluated at the ratios of recorded rewards to visits. -/
def escapeShares (β : Sensitivity) (z : State) : ℝ × ℝ :=
  shares β (z.2 / z.1)

/-- Conditional mean sufficient statistic when the selected label is i
and its reward has mean u. -/
def escapeOutcome (i : Classes) (u : ℝ) : State :=
  (Pi.single i 1, u • (Pi.single i 1 : Valuation Classes))

namespace Θ

variable (θ : Θ)

/-- The affine moment plane, in (x,y) order. -/
def escapePoint (p : ℝ × ℝ) : State := (θ.freq p, θ.weighted p)

/-- The linear part of the affine moment plane. -/
def escapeLift : (ℝ × ℝ) →L[ℝ] State :=
  let ab := θ.a • qProj
  let bc := θ.b • rProj
  (ContinuousLinearMap.pi fun i : Classes => ![ab, -ab-bc, bc] i).prod
    (ContinuousLinearMap.pi fun i : Classes =>
      ![θ.u • ab, -(θ.v • ab) - θ.w • bc, θ.z • bc] i)

/-- The coordinates of the historical frequency in (E.15). -/
def escapeFilter (z : State) : ℝ × ℝ :=
  (z.1 0 / θ.a, (z.1 2 - θ.c) / θ.b)

/-- Sup norm of the three affine discrepancies in (E.16). -/
def escapeError (z : State) : ℝ :=
  ‖z.2 - θ.weighted (θ.escapeFilter z)‖

theorem escapeError_nonneg (z : State) : 0 ≤ θ.escapeError z := norm_nonneg _

theorem escapePoint_sub (p q : ℝ × ℝ) :
    θ.escapePoint p - θ.escapePoint q = θ.escapeLift (p-q) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [escapePoint, escapeLift, freq, weighted, X, Y, qProj, rProj] <;> ring

theorem hasFDerivAt_escapePoint (p : ℝ × ℝ) :
    HasFDerivAt θ.escapePoint θ.escapeLift p := by
  have he : θ.escapePoint = fun q => θ.escapeLift q + θ.escapePoint 0 := by
    funext q
    apply sub_eq_iff_eq_add.mp
    simpa using θ.escapePoint_sub q 0
  exact he.symm ▸ θ.escapeLift.hasFDerivAt.add_const (θ.escapePoint 0)

theorem escapePoint_mem {p : ℝ × ℝ} (hp : p ∈ Square) :
    θ.escapePoint p ∈ sufficientStateDomain Classes := by
  refine ⟨⟨θ.freq_pos hp, ?_⟩, mem_univ _⟩
  rw [Fin.sum_univ_three]
  dsimp [escapePoint, freq, X, Y]
  linarith only [θ.mass]

theorem escapeFilter_point (p : ℝ × ℝ) : θ.escapeFilter (θ.escapePoint p) = p := by
  apply Prod.ext <;> simp [escapeFilter, escapePoint, freq, θ.a_pos.ne', θ.b_pos.ne']

theorem escapeError_point (p : ℝ × ℝ) : θ.escapeError (θ.escapePoint p) = 0 := by
  rw [escapeError, θ.escapeFilter_point]
  simp [escapePoint]

theorem escapeFilter_freq {z : State} (hmass : (∑ i, z.1 i) = 1) :
    θ.freq (θ.escapeFilter z) = z.1 := by
  rw [Fin.sum_univ_three] at hmass
  have ha := θ.a_pos.ne'
  have hb := θ.b_pos.ne'
  funext i
  fin_cases i
  · simp [freq, escapeFilter, mul_div_cancel₀ _ ha]
  · change θ.a * (1 - z.1 0 / θ.a) + θ.b * (1 - (z.1 2 - θ.c) / θ.b) = z.1 1
    rw [mul_sub, mul_sub θ.b, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hb]
    linarith [θ.mass]
  · simp [freq, escapeFilter, mul_div_cancel₀ _ hb]

theorem escapeError_eq {z : State} (hmass : (∑ i, z.1 i) = 1) :
    θ.escapeError z = ‖z - θ.escapePoint (θ.escapeFilter z)‖ := by
  rw [Prod.norm_def]
  simp [escapePoint, θ.escapeFilter_freq hmass, escapeError]

theorem sufficientDrift_eq (β : Sensitivity) (z : State) :
    sufficientDrift θ.tree β z = θ.escapePoint (escapeShares β z) - z := by
  dsimp only [sufficientDrift]
  rw [θ.propensity_eq, θ.rewardMass_eq]
  rfl

theorem escapeShares_point (β : Sensitivity) {p : ℝ × ℝ} (hp : p ∈ Square) :
    escapeShares β (θ.escapePoint p) = shares β (θ.values p) := by
  rw [θ.values_eq hp]
  rfl

/-- The equilibrium point equals the actual mean outcome under logit. -/
theorem escapePoint_shares (β : Sensitivity) (V : Valuation Classes) :
    θ.escapePoint (shares β V) = (propensity θ.tree β V, rewardMass θ.tree β V) := by
  rw [θ.propensity_eq, θ.rewardMass_eq]
  rfl

theorem escapeShares_eq {β : Sensitivity} {p : ℝ × ℝ} (hp : θ.field β p = 0) :
    escapeShares β (θ.escapePoint p) = p :=
  (θ.escapeShares_point β (θ.mem_of_field_zero hp)).trans ((θ.field_eq_zero_iff β p).mp hp)

theorem sufficientDrift_escapePoint {β : Sensitivity} {p : ℝ × ℝ} (hp : θ.field β p = 0) :
    sufficientDrift θ.tree β (θ.escapePoint p) = 0 := by
  rw [θ.sufficientDrift_eq, θ.escapeShares_eq hp, sub_self]

theorem escapeOutcome_AB :
    escapeOutcome 0 θ.u - escapeOutcome 1 θ.v = θ.escapeLift (1/θ.a, 0) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [escapeOutcome, escapeLift, qProj, rProj, θ.a_pos.ne']

theorem escapeOutcome_BC :
    escapeOutcome 2 θ.z - escapeOutcome 1 θ.w = θ.escapeLift (0, 1/θ.b) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [escapeOutcome, escapeLift, qProj, rProj, θ.b_pos.ne']

end Θ

end CQL.Cycling.Robust
