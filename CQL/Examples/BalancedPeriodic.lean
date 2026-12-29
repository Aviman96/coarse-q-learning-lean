module

public import CQL.Examples.BalancedDrift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# A nonconstant periodic gap orbit at every small positive damping

December Appendix I, physical pp. 149–150. Radii 1 and 100 straddle the
nonzero root of the limiting radial drift. The compact cutoff is outside
the observation region. There is no assumption of a Hopf theorem.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open PlanarReturn Real Set Filter
open scoped Topology

theorem scaled_cycle : ∀ᶠ s in 𝓝[>] (0:ℝ), Cycle (scaled s) := by
  apply small_cycle (a := 1) (b := 100) (R := 101) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (0:ℝ) < 1/18) scaled_smooth scaled_cont scaled_zero
    radius_cont _ (fun s _ => follows s) drift_cont
  · intro z hz
    rw [drift_zero,hz]
    norm_num
  · intro z hz
    rw [drift_zero,hz]
    norm_num
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/100)] with s hs
    exact ray (by rwa [Metric.mem_ball,dist_zero_right,norm_eq_abs] at hs)

theorem periodic_gap : ∃ δ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) δ, Cycle (fun x => gapField x - ε • x) := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp scaled_cycle
  refine ⟨r^2,sq_pos_of_pos hr,?_⟩
  intro ε he
  have hp := Real.sqrt_pos_of_pos he.1
  have hl : √ε < r := (Real.sqrt_lt he.1.le (show 0 < r from hr).le).mpr he.2
  have hc : Cycle (scaled (√ε)) := h ⟨hp,hl⟩
  simpa only [Real.sq_sqrt he.1.le] using gap_cycle hp hc

end CQL.Examples.BalancedExample
