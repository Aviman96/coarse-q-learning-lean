module

public import CQL.Dynamics.CorrectiveAssessment
public import CQL.Dynamics.ShiftedDerivativeComparison
public import CQL.Dynamics.ForwardDomain
import Mathlib.Tactic.Ring

/-!
# Pairwise normalized contraction on the payoff box

Theorem D.2 (D.4), Appendix D, lines 1853–1892, physical PDF p. 70.
The shifted field has Lipschitz bound k on the invariant box whereas the
subtracted scalar multiple of the identity is k+1. Their difference gives
the exact rate one, independently of the damping scale.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

theorem IsNormalizedTrajectoryOn.mapsTo_payoffBox {a b : ℝ} {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Icc a b)) (h0 : v a ∈ payoffBox T) :
    MapsTo v (Icc a b) (payoffBox T) := by
  intro t ht
  have h := hv.mapsTo_valuationTrappingBox ht
  exact ⟨fun i => by simpa only [min_eq_right (h0.1 i)] using h.1 i,
    fun i => by simpa only [max_eq_right (h0.2 i)] using h.2 i⟩

/-- Sharp pairwise estimate for normalized solutions whose initial valuations lie in K. -/
theorem CovarianceOnBox.normalizedContraction {v u : ℝ → Valuation S} (hcov : CovarianceOnBox T β)
    (hv0 : v 0 ∈ payoffBox T) (hu0 : u 0 ∈ payoffBox T)
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) (hu : IsNormalizedTrajectoryOn T β u (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) : ‖v t - u t‖ ≤ Real.exp (-t)*‖v 0-u 0‖ := by
  have hvw : IsNormalizedTrajectoryOn T β v (Icc 0 t) := hv.mono Icc_subset_Ici_self
  have huw : IsNormalizedTrajectoryOn T β u (Icc 0 t) := hu.mono Icc_subset_Ici_self
  let k := assessmentDamping T β
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖normalizedDrift T β (v s) - normalizedDrift T β (u s) + (k+1) • (v s-u s)‖ ≤
        (k+1-1)*‖v s-u s‖ + 0*Real.exp (-1*s) := by
    have he : normalizedDrift T β (v s) - normalizedDrift T β (u s) + (k+1) • (v s-u s) =
        shiftedAssessment T β (v s) - shiftedAssessment T β (u s) := by
      funext i
      change (_ - v s i)-(_ - u s i)+(k+1)*(v s i-u s i) =
        k*v s i+assessment T β (v s) i-(k*u s i+assessment T β (u s) i)
      ring
    simpa [he] using hcov.shifted_norm_sub_le (hvw.mapsTo_payoffBox hv0 hs) (huw.mapsTo_payoffBox hu0 hs)
  simpa using norm_le_exp_of_shifted_deriv_le (u := fun s => v s-u s) (μ := k+1) (a := 1) (B := 0) ht
    (fun s hs => (hvw s hs).sub (huw s hs)) hb

end CQL
