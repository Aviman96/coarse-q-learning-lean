module

public import CQL.Math.ReturnRectangle
public import CQL.Math.CompactSemiflow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rotations used as the limiting flow for the two-variable return
argument, December Appendix I. Time is measured in the rescaled units. -/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Real Metric CQL.Persistence

def spin (ω : ℝ) (z : Plane) : Plane := (-ω*z.2,ω*z.1)
def turn (ω r t : ℝ) : Plane := (r * cos (ω*t),r * sin (ω*t))
def sqrad (z : Plane) : ℝ := z.1^2 + z.2^2

variable {ω r t R : ℝ}

@[simp] theorem turn_zero (ω r : ℝ) : turn ω r 0 = (r,0) := by simp [turn]

@[simp] theorem sqrad_turn (ω r t : ℝ) : sqrad (turn ω r t) = r^2 := by
  simp only [sqrad,turn,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem turn_deriv (ω r t : ℝ) : HasDerivAt (turn ω r) (spin ω (turn ω r t)) t := by
  have ht := (hasDerivAt_id' t).const_mul ω
  unfold spin turn
  apply HasDerivAt.prodMk
  · convert ht.cos.const_mul r using 1
    ring
  · convert ht.sin.const_mul r using 1
    ring

theorem turn_le (hr : 0 ≤ r) (ω t : ℝ) : ‖turn ω r t‖ ≤ r := by
  simp only [turn,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
  exact ⟨mul_le_of_le_one_right hr (abs_cos_le_one _),
    mul_le_of_le_one_right hr (abs_sin_le_one _)⟩

/-- On the circle the compact cutoff leaves the unperturbed solution
unchanged for all positive times. -/
theorem turn_agree {G : Plane → Plane} {Φ : ℝ → Plane → Plane}
    (hg : ContDiff ℝ 1 G) (he : EqOn G (spin ω) (closedBall 0 R))
    (hf : Forward (closedBall 0 (R+1)) G Φ) (hr : 0 ≤ r) (hb : r ≤ R)
    (ht : 0 ≤ t) : Φ t (r,0) = turn ω r t := by
  have hmem (u : ℝ) : turn ω r u ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    exact (turn_le hr _ _).trans hb
  have hmem' (u : ℝ) : turn ω r u ∈ closedBall 0 (R+1) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (hmem u)
  have hc : Solution (closedBall 0 (R+1)) G (turn ω r) := by
    refine ⟨fun u _ => hmem' u,fun u _ => ?_⟩
    change HasDerivWithinAt (turn ω r) (G (turn ω r u)) _ _
    rw [he (hmem u)]
    exact (turn_deriv _ _ _).hasDerivWithinAt
  have ha : (r,(0:ℝ)) ∈ closedBall (0:Plane) (R+1) := by simpa using hmem' 0
  exact (hf.sol _ ha).unique hc (isCompact_closedBall _ _) (fun _ _ => hg.contDiffAt)
    ((hf.zero _ ha).trans (turn_zero _ _).symm) ht

/-- A time interval straddling a full turn, with the entire arc strictly
in the right half-plane. -/
theorem window_angles (hω : 0 < ω) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧
      (∀ r > (0:ℝ), (turn ω r c).2 < 0) ∧ (∀ r > (0:ℝ), 0 < (turn ω r d).2) ∧
      ∀ r > (0:ℝ), ∀ t ∈ Icc c d, 0 < (turn ω r t).1 := by
  let c := (2*π - π/4) / ω
  let d := (2*π + π/4) / ω
  have hc : ω*c = 2*π - π/4 := mul_div_cancel₀ _ hω.ne'
  have hd : ω*d = 2*π + π/4 := mul_div_cancel₀ _ hω.ne'
  refine ⟨c,d,div_pos (by linarith [Real.pi_pos]) hω,
    (div_lt_div_iff_of_pos_right hω).mpr (by linarith [Real.pi_pos]),?_,?_,?_⟩
  · intro r hr
    apply mul_neg_of_pos_of_neg hr
    rw [← Real.sin_sub_two_pi,hc]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith [Real.pi_pos]
  · intro r hr
    apply mul_pos hr
    rw [← Real.sin_sub_two_pi,hd]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  · intro r hr t ht
    apply mul_pos hr
    rw [← Real.cos_sub_two_pi]
    have h₁ := mul_le_mul_of_nonneg_left ht.1 hω.le
    have h₂ := mul_le_mul_of_nonneg_left ht.2 hω.le
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

end CQL.PlanarReturn
