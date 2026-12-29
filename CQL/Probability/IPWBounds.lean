module

public import CQL.Probability.IPWAverage
public import CQL.Probability.IPWSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded path and a slowly moving proxy

The correction is the tail of the convergent reward martingale.
Convexity acts on the corrected process. Its bounded targets can
depend on the entire sample path.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Filter Set
open scoped Topology

variable {S : Type*} [Fintype S]

theorem corrected (v c : ℕ → S → ℝ) (r m : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ k, |m k| ≤ M) (hc : ∀ k s, 0 ≤ c k s ∧ c k s ≤ scale k)
    (hv : ∀ k s, v (k+1) s = v k s + c k s * (r k - v k s))
    (h : ∀ s, Series fun k => c k s * (r k - m k)) :
    ∃ (B : ℝ) (u : ℕ → S → ℝ), 0 ≤ B ∧
      (∀ k, ‖v k‖ ≤ B) ∧ (∀ k, ‖u k‖ ≤ B) ∧
      Tendsto (fun k => v k - u k) atTop (𝓝 0) ∧
      ∀ k, ‖u (k+1) - u k‖ ≤ scale k * B := by
  let p (k : ℕ) (s : S) := partialSum (fun j => c j s * (r j - m j)) k
  choose L hL using h
  have hp : Tendsto p atTop (𝓝 L) := tendsto_pi_nhds.mpr hL
  let z (k : ℕ) := p k - L
  let u (k : ℕ) := v k - z k
  have hz : Tendsto z atTop (𝓝 0) := by simpa only [sub_self] using hp.sub_const L
  obtain ⟨C, hC⟩ := hz.norm.bddAbove_range
  have bz (k : ℕ) : ‖z k‖ ≤ C := hC (mem_range_self k)
  have hc0 := (norm_nonneg _).trans (bz 0)
  let A := max ‖u 0‖ (M+C)
  have ha : M+C ≤ A := le_max_right _ _
  have ha0 : 0 ≤ A := (norm_nonneg _).trans (le_max_left _ _)
  have inc (k : ℕ) (s : S) : u (k+1) s - u k s = c k s * (m k - v k s) := by
    have d : p (k+1) s - p k s = c k s * (r k - m k) := partial_step _ _
    dsimp only [u, z, Pi.sub_apply]
    rw [hv, (sub_eq_iff_eq_add.mp d)]
    ring
  have bu (k : ℕ) : ‖u k‖ ≤ A := by
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      apply (pi_norm_le_iff_of_nonneg ha0).mpr
      intro s
      have eqn : u (k+1) s = (1 - c k s) * u k s + c k s * (m k - z k s) := by
        rw [sub_eq_iff_eq_add.mp (inc k s)]
        dsimp only [u, Pi.sub_apply]
        ring
      have hb : |m k - z k s| ≤ A := (abs_sub _ _).trans
        ((add_le_add (hm k) ((norm_le_pi_norm _ _).trans (bz k))).trans ha)
      rw [Real.norm_eq_abs, eqn]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hc k s).1,
        abs_of_nonneg (sub_nonneg.mpr ((hc k s).2.trans (scale_lt k).le))]
      calc
        _ ≤ (1-c k s) * A + c k s * A := add_le_add
          (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans ih)
            (sub_nonneg.mpr ((hc k s).2.trans (scale_lt k).le)))
          (mul_le_mul_of_nonneg_left hb (hc k s).1)
        _ = A := by ring
  have bv (k : ℕ) : ‖v k‖ ≤ A+C := by
    rw [show v k = u k + z k from (sub_add_cancel _ _).symm]
    exact (norm_add_le _ _).trans (add_le_add (bu k) (bz k))
  have b0 : 0 ≤ M + (A+C) := by positivity
  refine ⟨M + (A+C), u, b0, fun k => (bv k).trans (by linarith),
    fun k => (bu k).trans (by linarith), ?_, fun k => ?_⟩
  · exact hz.congr fun k => (sub_sub_cancel (v k) (z k)).symm
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (scale_pos k).le b0)).mpr
    intro s
    rw [Pi.sub_apply, inc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc k s).1]
    exact mul_le_mul (hc k s).2 ((abs_sub _ _).trans
      (add_le_add (hm k) ((norm_le_pi_norm _ _).trans (bv k)))) (abs_nonneg _) (scale_pos k).le

end CQL.Probability.IPW
