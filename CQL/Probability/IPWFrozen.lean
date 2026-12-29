module

public import CQL.Probability.IPWGains
public import CQL.Dynamics.RelaxationLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The fast mean equation when valuations are held fixed

December A.9 and its setup. A positive estimate has a forward solution
in the simplex interior. Every solution of the frozen equation converges
to the unique stationary value.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW
open Set Filter
open scoped Topology

theorem cutoff_decreasing : StrictAnti cutoff := by
  intro i j hij
  exact Real.rpow_lt_rpow_of_neg (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr hij : (i : ℝ) < j) _) (by norm_num)

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

def Frozen (y : ℝ → Valuation S) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (propensity T β v - y t) (Ici 0) t

theorem frozen_unique (w : Valuation S) :
    propensity T β v - w = 0 ↔ w = propensity T β v :=
  sub_eq_zero.trans eq_comm

theorem frozen_exists (w : Valuation S) (hw : w ∈ positiveSimplex S) :
    ∃ y, y 0 = w ∧ Frozen T β v y ∧ MapsTo y (Ici 0) (positiveSimplex S) := by
  let L := propensity T β v
  let y (t : ℝ) := L + Real.exp (-t) • (w-L)
  have hc : L ∈ positiveSimplex S := propensity_mem_positiveSimplex T β v
  refine ⟨y, by simp [y], ?_, ?_⟩
  · intro t _
    apply hasDerivWithinAt_pi.mpr
    intro s
    have d := ((((hasDerivAt_id' t).neg.exp).mul_const (w s - L s)).const_add (L s))
    apply d.hasDerivWithinAt.congr_deriv
    change Real.exp (-t) * (-1) * (w s - L s) = L s - (L s + Real.exp (-t) * (w s - L s))
    ring
  · intro t ht
    have ht' : 0 ≤ t := ht
    have h₁ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor
    · intro s
      change 0 < L s + Real.exp (-t) * (w s - L s)
      rw [show L s + Real.exp (-t) * (w s - L s) =
        (1 - Real.exp (-t)) * L s + Real.exp (-t) * w s by ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) (hc.1 s).le)
        (mul_pos (Real.exp_pos _) (hw.1 s))
    · simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hc.2, hw.2, sub_self, mul_zero, add_zero]

theorem frozen_attraction (y : ℝ → Valuation S) (hy : Frozen T β v y) :
    Tendsto y atTop (𝓝 (propensity T β v)) :=
  tendsto_pi_nhds.mpr fun s => tendsto_relaxation_of_tendsto
    (fun _ => propensity T β v s) (fun u => y u s) _ continuousOn_const tendsto_const_nhds
    (fun u hu => hasDerivWithinAt_pi.mp (hy u hu) s)

end CQL.Probability.IPW
