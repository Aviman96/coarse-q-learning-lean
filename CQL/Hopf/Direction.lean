module

public import CQL.Hopf.Smooth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angular coordinate, with the linear angular clock -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set
open scoped Topology

def omega := √3
def turn := 2*π/omega
def axis : Pair := (1,0)
def direction (t : ℝ) : Pair := (cos (omega*t),omega*sin (omega*t))

theorem omega_pos : 0 < omega := by unfold omega; positivity
theorem omega_sq : omega^2 = 3 := Real.sq_sqrt (by norm_num)
theorem turn_pos : 0 < turn := div_pos (by positivity) omega_pos
theorem axis_unit : axis ∈ unit := by norm_num [axis,unit,energy]

theorem direction_unit (t : ℝ) : direction t ∈ unit := by
  change cos (omega*t)^2+(omega*sin (omega*t))^2/3 = 1
  rw [mul_pow,omega_sq]
  linarith [cos_sq_add_sin_sq (omega*t)]

@[simp] theorem direction_zero : direction 0 = axis := by simp [direction,axis]

theorem direction_period : Function.Periodic direction turn := by
  intro t
  simp [direction,mul_add,turn,mul_div_cancel₀ _ omega_pos.ne']

theorem direction_ne {t : ℝ} (ht : t ∈ Ioo 0 turn) : direction t ≠ axis := by
  intro he
  have h : cos (omega*t) = 1 := congrArg Prod.fst he
  have hp := mul_pos omega_pos ht.1
  have hlt : omega*t < 2*π := by
    rw [mul_comm]
    exact (lt_div_iff₀ omega_pos).mp ht.2
  exact hp.ne ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hlt).mp h).symm

theorem direction_covers {n : Pair} (hn : n ∈ unit) : ∃ t, direction t = n := by
  change n.1^2+n.2^2/3 = 1 at hn
  have hx : -1 ≤ n.1 := by nlinarith [sq_nonneg n.2]
  have hy : n.1 ≤ 1 := by nlinarith [sq_nonneg n.2]
  have hs : (omega * sin (arccos n.1))^2 = n.2^2 := by
    rw [mul_pow,omega_sq,sin_arccos,Real.sq_sqrt (by nlinarith [sq_nonneg n.2])]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact ⟨arccos n.1/omega, Prod.ext (by simp [direction,mul_div_cancel₀ _ omega_pos.ne',
      cos_arccos hx hy]) (by simp [direction,mul_div_cancel₀ _ omega_pos.ne',h])⟩
  · refine ⟨-(arccos n.1)/omega, Prod.ext ?_ ?_⟩ <;>
      simp [direction,mul_div_cancel₀ _ omega_pos.ne',cos_arccos hx hy,h]

theorem direction_deriv (t : ℝ) : HasDerivAt direction (spin (direction t)) t := by
  have ht := (hasDerivAt_id' t).const_mul omega
  unfold direction spin
  apply HasDerivAt.prodMk
  · refine ht.cos.congr_deriv ?_
    ring
  · refine (ht.sin.const_mul omega).congr_deriv ?_
    dsimp
    linear_combination cos (omega*t)*omega_sq

@[fun_prop] theorem direction_cont : Continuous direction := by unfold direction; fun_prop

theorem energy_constant {Y : ℝ → Pair} {c : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt Y (c t • spin (Y t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) : energy (Y t) = energy (Y a) := by
  have h (x) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun q => energy (Y q)) 0 (Icc a b) x := by
    have X := hasFDerivAt_fst.comp_hasDerivWithinAt x (hd x hx)
    have Z := hasFDerivAt_snd.comp_hasDerivWithinAt x (hd x hx)
    refine ((X.pow 2).add ((Z.pow 2).div_const 3)).congr_deriv ?_
    change (2:ℕ)*(Y x).1^((2:ℕ)-1)*(c x*(-(Y x).2)) +
      (2:ℕ)*(Y x).2^((2:ℕ)-1)*(c x*(3*(Y x).1))/3 = 0
    ring
  have hnorm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) h (C := 0) (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [sub_eq_zero] using hnorm

theorem direction_identify {Y Z : ℝ → Pair} {c : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt Y (c t • spin (Y t)) (Ici 0) t)
    (he : ∀ t ≥ 0, HasDerivWithinAt Z (c t • spin (Z t)) (Ici 0) t)
    (h0 : Y 0 = Z 0) (t : ℝ) (ht : 0 ≤ t) : Y t = Z t := by
  have h (q) (hq : q ∈ Icc 0 t) :
      HasDerivWithinAt (Y-Z) (c q • spin ((Y-Z) q)) (Icc 0 t) q := by
    refine (((hd q hq.1).sub (he q hq.1)).mono Icc_subset_Ici_self).congr_deriv ?_
    rw [← smul_sub]
    congr 1
    apply Prod.ext <;> simp [spin] <;> ring
  have hv := energy_constant h (right_mem_Icc.mpr ht)
  simp only [Pi.sub_apply,h0,sub_self] at hv
  change (Y t-Z t).1^2 + (Y t-Z t).2^2/3 = (0:ℝ)^2+0^2/3 at hv
  refine sub_eq_zero.mp (Prod.ext ?_ ?_)
  · change (Y t-Z t).1 = 0
    nlinarith [sq_nonneg (Y t-Z t).2]
  · change (Y t-Z t).2 = 0
    nlinarith [sq_nonneg (Y t-Z t).1]

end CQL.Cycling.Hopf
