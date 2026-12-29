module

public import CQL.Bayesian.TailCenter
public import CQL.Bayesian.Intervals
import Mathlib.Tactic.Linarith

/-!
# Reconstructing a simplex vector from a head window and tail ball

Use open coordinate balls throughout. Coordinates outside the current
alphabet play no role.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open Set
variable {Y : Type*} {s : Finset Y} {i : Y} {q z x : Y → ℝ} {r t : ℝ}

def region (s : Finset Y) (q : Y → ℝ) (r : ℝ) : Set (Y → ℝ) :=
  {x | ∀ j ∈ s, |x j - q j| < r}

theorem measurable_region [Fintype Y] (s : Finset Y) (q : Y → ℝ) (r : ℝ) :
    MeasurableSet (region s q r) := by
  simp only [region,ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (((continuous_apply j).sub (continuous_const (y := q j))).abs.measurable)
    measurable_const

theorem stick_error {b v w : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t ∈ window b r) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hv : |v - w| < radius b r) :
    |(1-t)*v - (1-b)*w| < r := by
  obtain ⟨_,hu,hl,he⟩ := head_estimates hb hb' hr hr' ht
  have hR := residual_pos hb' hr
  have ht' : 0 < 1-t := by linarith
  calc
    _ = |(1-t)*(v-w) + (b-t)*w| := by congr 1; ring
    _ ≤ |(1-t)*(v-w)| + |(b-t)*w| := abs_add_le _ _
    _ = (1-t)*|v-w| + |t-b| * w := by
      rw [abs_mul,abs_mul,abs_of_pos ht',abs_of_nonneg hw,abs_sub_comm b t]
    _ ≤ (2*residual b r)*radius b r + |t-b| :=
      add_le_add (mul_le_mul hl hv.le (abs_nonneg _) (by positivity))
        (mul_le_of_le_one_right (abs_nonneg _) hw')
    _ < r := by rw [radius_cost hb' hr]; linarith

theorem stick_mem [DecidableEq Y] (hi : i ∉ s) (hq : Center (insert i s) q)
    (hz : Center s z) (he : ∀ j ∈ s, (1-q i)*z j = q j)
    (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t ∈ window (q i) r) (hx : x ∈ region s z (radius (q i) r)) :
    stick i (t,x) ∈ region (insert i s) q r := by
  have hb := hq.1 i (Finset.mem_insert_self i s)
  have hb' := hq.le (Finset.mem_insert_self i s)
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · simpa only [stick,ite_true] using
      ((head_estimates hb hb' hr hr' ht).2.2.2.trans (half_lt_self hr))
  have hne : j ≠ i := fun e => hi (e ▸ hj)
  rw [stick,ite_eq_right hne,← he j hj]
  exact stick_error hb hb' hr hr' ht (hz.1 j hj) (hz.le hj) (hx j hj)

end CQL.Bayesian.Thickness
