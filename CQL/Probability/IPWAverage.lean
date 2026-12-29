module

public import CQL.Probability.IPWGains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noise removal on the fast clock

The moving target may fail to have a limit. Subtract the convergent
noise tail from the error and use divergence of the sum of the gains.
No rate of convergence of the martingale series is required.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Filter
open scoped Topology

theorem fast_average (e r : ℕ → ℝ)
    (step : ∀ k, e (k+1) = (1-fast k) * e k + fast k * r k)
    (hr : Tendsto r atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  have hb (k : ℕ) (hk : N ≤ k) :
      |e (k+1)| ≤ (1-fast k) * |e k| + fast k * (ε/2) := by
    have hu : |r k| < ε/2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hN k hk
    rw [step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (fast_lt k).le),
      abs_of_pos (fast_pos k)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.le (fast_pos k).le)
  have he : ∃ k ≥ N, |e k| < ε := by
    by_contra! h
    let s (n : ℕ) := ∑ k ∈ Finset.range n, fast k
    have de (n : ℕ) (hn : N ≤ n) : |e n| + (ε/2) * s n ≤ |e N| + (ε/2) * s N := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        rw [show s (k+1) = s k + fast k from Finset.sum_range_succ _ k]
        nlinarith only [ih, hb k hk, mul_le_mul_of_nonneg_left (h k hk) (fast_pos k).le]
    have ht : Tendsto (fun n => (ε/2) * s n) atTop atTop :=
      fast_unbounded.const_mul_atTop (half_pos hε)
    obtain ⟨n, hn, hu⟩ := ((eventually_ge_atTop N).and
      (ht.eventually (eventually_gt_atTop (|e N| + (ε/2) * s N)))).exists
    exact hu.not_ge ((le_add_of_nonneg_left (abs_nonneg _)).trans (de n hn))
  obtain ⟨k, hk, hlow⟩ := he
  refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  induction n, hn using Nat.le_induction with
  | base => exact hlow
  | succ n hn ih =>
      have hm := mul_lt_mul_of_pos_left ih (sub_pos.mpr (fast_lt n))
      nlinarith only [hb n (hk.trans hn), hm, mul_pos (fast_pos n) hε]

theorem track (z L u p : ℕ → ℝ) {a : ℝ} (hp : Tendsto p atTop (𝓝 a))
    (hz : ∀ k, z (k+1) = z k + fast k * (u k - z k) + (p (k+1) - p k))
    (hu : Tendsto (fun k => u k - L k) atTop (𝓝 0))
    (hL : Tendsto (fun k => (L (k+1) - L k) / fast k) atTop (𝓝 0)) :
    Tendsto (fun k => z k - u k) atTop (𝓝 0) := by
  let e (k : ℕ) := z k - L k - (p k - a)
  let r (k : ℕ) := (u k - L k) - (p k - a) - (L (k+1)-L k) / fast k
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self, sub_zero] using (hu.sub (hp.sub_const a)).sub hL
  have he : Tendsto e atTop (𝓝 0) := by
    apply fast_average _ _ _ hr
    intro k
    dsimp [e, r]
    rw [hz, mul_sub (fast k) _ (_ / fast k), mul_div_cancel₀ _ (fast_pos k).ne']
    ring
  have ht := (he.add (hp.sub_const a)).sub hu
  rw [sub_self, add_zero, sub_zero] at ht
  exact ht.congr fun k => by dsimp [e]; ring

end CQL.Probability.IPW
