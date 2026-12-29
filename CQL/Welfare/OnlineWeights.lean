module

public import CQL.Welfare.OnlineAggregation
public import CQL.Welfare.OnlineCalibration

/-!
# Pathwise calibration by arbitrary nonnegative own-observation weights

Appendix F, lines 4024–4035 and 4186–4230, PDF pp. 100, 102–103.
The eventual denominator and prior-share assumptions are local to the class.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace CQL.OnlineWelfare.OwnWeights

variable {Ω S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
variable {T : ReducedTree S} {P : Measure Ω}

/-- Every date with a positive denominator has the exact constant-payoff
decomposition in the proof of F.9. -/
theorem constant_score_eq (W : OwnWeights S Ω) (X : Process T P) {s : S} {c : ℝ}
    (hrep : W.Represents X s) (hobs : X.ConstantObservations s c) :
    ∀ᵐ x ∂P, ∀ k, 0 < W.denominator X s k x →
      X.score k x s = c + W.priorShare X s k x * (X.score 0 x s - c) := by
  filter_upwards [hrep, hobs] with x hx hc
  intro k hk
  rw [hx k hk]
  exact own_weighted_constant (visits X s k x) (fun j => W.weight s k j x)
    (fun j => X.reward j x) hk (fun j hj => hc j (Finset.mem_filter.mp hj).2)

/-- A vanishing initial share gives almost sure calibration to the constant,
including when weights depend on past menus and realized rewards. -/
theorem calibratedAt (W : OwnWeights S Ω) (X : Process T P) {s : S} {c : ℝ}
    (h : W.Aggregates X s) (hobs : X.ConstantObservations s c) : X.CalibratedAt s c := by
  filter_upwards [W.constant_score_eq X h.1 hobs, h.2] with x heq hprior
  have hl : Tendsto (fun k => c + W.priorShare X s k x * (X.score 0 x s - c)) atTop (𝓝 c) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hprior.2.mul_const (X.score 0 x s - c))
  exact hl.congr' (hprior.1.mono fun k hk => (heq k hk).symm)

/-- When the actual observations are in the class's payoff interval, the
distance to that interval vanishes. The comparison does not impose any moment
or independence restriction on the history-dependent weights. -/
theorem intervalCalibrated (W : OwnWeights S Ω) (X : Process T P) {s : S}
    (h : W.Aggregates X s) (hobs : ∀ᵐ x ∂P, ∀ j, X.choice j x = s →
      X.reward j x ∈ Icc (payoffMin T s) (payoffMax T s)) : X.IntervalCalibrated s := by
  filter_upwards [h.1, h.2, hobs] with x heq hprior hcell
  have lim : Tendsto (fun k => W.priorShare X s k x * |X.score 0 x s - payoffMin T s|)
      atTop (𝓝 0) := by simpa only [zero_mul] using hprior.2.mul_const |X.score 0 x s - payoffMin T s|
  apply squeeze_zero' (.of_forall fun _ => Metric.infDist_nonneg) _ lim
  filter_upwards [hprior.1] with k hk
  rw [heq k hk]
  exact own_weighted_infDist_le (visits X s k x) (fun j => W.weight s k j x)
    (fun j => X.reward j x) (W.prior_nonneg s k x)
    (fun j hj => W.weight_nonneg s k j x (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
    (payoffMin_le_max T s) hk (fun j hj => hcell j (Finset.mem_filter.mp hj).2)

end CQL.OnlineWelfare.OwnWeights
