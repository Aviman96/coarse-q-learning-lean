module

public import CQL.Welfare.OnlineSetting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint ordering and finite own-payoff weights

Appendix F, lines 3985–4005, 4024–4035 and 4186–4230, PDF pp. 100, 102–103.
The finite identities hold separately on each path. Weights can be recomputed
at every date from the whole observed history.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace CQL.OnlineWelfare

/-- Two ordered payoff intervals at a strictly positive distance give eventual
strict ordering of any asymptotically calibrated endpoint scores. -/
theorem eventually_lt_of_interval_calibration {l u l' u' : ℝ} (hI : l ≤ u)
    (hJ : l' ≤ u') (hsep : u < l') {v w : ℕ → ℝ}
    (hv : Tendsto (fun k => Metric.infDist (v k) (Icc l u)) atTop (𝓝 0))
    (hw : Tendsto (fun k => Metric.infDist (w k) (Icc l' u')) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, v k < w k := by
  have hgap : 0 < (l' - u) / 2 := by linarith
  filter_upwards [hv.eventually_lt_const hgap, hw.eventually_lt_const hgap] with k hk hj
  obtain ⟨y, hy, hvy⟩ := (Metric.infDist_lt_iff (nonempty_Icc.mpr hI)).mp hk
  obtain ⟨z, hz, hwz⟩ := (Metric.infDist_lt_iff (nonempty_Icc.mpr hJ)).mp hj
  rw [Real.dist_eq, abs_lt] at hvy hwz
  linarith only [hy.2, hz.1, hvy.2, hwz.1]

/-- If each observation is the same constant, the deviation of the weighted
score from that constant equals the prior share times its initial deviation. -/
theorem own_weighted_constant {I : Type*} (dates : Finset I) (w r : I → ℝ)
    {a v₀ c : ℝ} (hpos : 0 < a + ∑ j ∈ dates, w j) (hr : ∀ j ∈ dates, r j = c) :
    (a * v₀ + ∑ j ∈ dates, w j * r j) / (a + ∑ j ∈ dates, w j) =
      c + (a / (a + ∑ j ∈ dates, w j)) * (v₀ - c) := by
  have hs : (∑ j ∈ dates, w j * r j) = (∑ j ∈ dates, w j) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [hr j hj]
  rw [hs]
  field_simp [hpos.ne']
  ring

/-- Replacing the initial score by the left endpoint puts the weighted mean in
the payoff interval and moves it by exactly the initial share times a fixed
distance. This also covers zero total observation weight at an individual date. -/
theorem own_weighted_infDist_le {I : Type*} (dates : Finset I) (w r : I → ℝ)
    {a v₀ l u : ℝ} (ha : 0 ≤ a) (hw : ∀ j ∈ dates, 0 ≤ w j) (hI : l ≤ u)
    (hpos : 0 < a + ∑ j ∈ dates, w j) (hr : ∀ j ∈ dates, r j ∈ Icc l u) :
    Metric.infDist ((a * v₀ + ∑ j ∈ dates, w j * r j) / (a + ∑ j ∈ dates, w j))
      (Icc l u) ≤ a / (a + ∑ j ∈ dates, w j) * |v₀ - l| := by
  let D := a + ∑ j ∈ dates, w j
  let Y := ∑ j ∈ dates, w j * r j
  let z := (a * l + Y) / D
  have hz : z ∈ Icc l u := by
    constructor
    · apply (le_div_iff₀ hpos).2
      change l * (a + ∑ j ∈ dates, w j) ≤ a * l + Y
      rw [mul_add, mul_comm l a, mul_comm l, Finset.sum_mul]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hr j hj).1 (hw j hj))
    · apply (div_le_iff₀ hpos).2
      change a * l + Y ≤ u * (a + ∑ j ∈ dates, w j)
      rw [mul_add, mul_comm u a, mul_comm u, Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hI ha)
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hr j hj).2 (hw j hj))
  apply (Metric.infDist_le_dist_of_mem hz).trans_eq
  change dist ((a * v₀ + Y) / D) ((a * l + Y) / D) = (a / D) * |v₀ - l|
  rw [Real.dist_eq, ← sub_div, show a * v₀ + Y - (a * l + Y) = a * (v₀ - l) by ring,
    abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hpos]
  ring

end CQL.OnlineWelfare
