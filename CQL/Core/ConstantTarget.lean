module

public import CQL.Core.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Constant assessment in sufficient-statistic coordinates

Proposition A.8, Appendix A, lines 434–467 (PDF p. 52). When the conditional
mean is constant, the sufficient-statistic field gives a closed equation for
the residual `y - c * x`.
-/

@[expose] public section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- In the order `(x,y)`, the field satisfies `dy - c * dx = -(y - c * x)`. -/
theorem sufficientDrift_sub_const_mul (T : ReducedTree S) (β : Sensitivity) (c : Valuation S)
    (hc : ∀ v, assessment T β v = c) (x : PositiveSimplex S) (y : Valuation S) :
    (sufficientDrift T β (x.val, y)).2 - c * (sufficientDrift T β (x.val, y)).1 =
      -(y - c * x.val) := by
  funext s
  change rewardMass T β (y / x.val) s - y s - c s * (propensity T β (y / x.val) s - x.val s) =
    -(y s - c s * x.val s)
  have h := assessment_mul_propensity T β (y / x.val) s
  rw [hc] at h
  rw [← h]
  ring

/-- The first identity in the display at Appendix lines 446–450 along any sufficient trajectory. -/
theorem IsSufficientTrajectoryOn.hasDerivWithinAt_sub_const_mul {T : ReducedTree S}
    {β : Sensitivity} {z : ℝ → Valuation S × Valuation S} {I : Set ℝ}
    (hz : IsSufficientTrajectoryOn T β z I) {c : Valuation S}
    (hc : ∀ v, assessment T β v = c) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun u => (z u).2 - c * (z u).1) (-((z t).2 - c * (z t).1)) I t := by
  have h := hz.2 t ht
  have dx : HasDerivWithinAt (fun u => (z u).1) (sufficientDrift T β (z t)).1 I t := by
    simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t h
  have dy : HasDerivWithinAt (fun u => (z u).2) (sufficientDrift T β (z t)).2 I t := by
    simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t h
  have hf := sufficientDrift_sub_const_mul T β c hc ⟨(z t).1, (hz.1 ht).1⟩ (z t).2
  rw [← hf]
  exact dy.sub (dx.const_mul c)

/-- Under full class availability, the target in Proposition A.8 is the full menu's payoff vector. -/
theorem assessment_of_full_availability (T : ReducedTree S) (hfull : mass0 T Finset.univ = 1)
    (β : Sensitivity) (v : Valuation S) : assessment T β v = payoff0 T Finset.univ := by
  have hm : Finset.univ ∈ T.support.menus := (mass0_pos_iff T _).mp (hfull ▸ zero_lt_one)
  let full : Menu T.support := ⟨Finset.univ, hm⟩
  have hmass : T.parameters.mass full = 1 := (mass0_of_mem T hm).symm.trans hfull
  have only_menu (ω : Menu T.support) : ω.val = Finset.univ := by
    by_contra h
    have hne : ω ≠ full := fun heq => h (congrArg Subtype.val heq)
    have hlt := Finset.single_lt_sum hne (Finset.mem_univ full) (Finset.mem_univ ω)
      (T.parameters.mass_pos ω) (fun ν _ _ => (T.parameters.mass_pos ν).le)
    rw [hmass, T.parameters.sum_mass] at hlt
    exact (lt_irrefl _ hlt)
  funext s
  rw [assessment_eq_weightedSum]
  simp_rw [only_menu]
  rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]

end CQL
