module

public import CQL.Examples.BalancedScale
import Mathlib.Tactic.Ring

/-!
# Expansion of the rescaled balanced example

The quadratic and cubic coefficients are in the manuscript coordinates
(u,w). The order-two term in the scaled equation includes the exact
linear damping, which is not part of the critical cubic.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open PlanarReturn Real

def quad (z : Plane) : Plane :=
  (11*z.1^2/1152 + 11*z.1*z.2/1728 - 53*z.2^2/10368,
    -25*z.1^2/3456 - 23*z.1*z.2/576 - 5*z.2^2/3456)

def cube (z : Plane) : Plane :=
  (-7*z.1^3/18432 - 119*z.1^2*z.2/18432 - 757*z.1*z.2^2/165888 + 10811*z.2^3/1492992,
    103*z.1^3/165888 + 77*z.1^2*z.2/6144 + 95*z.1*z.2^2/55296 - 145*z.2^3/497664)

def cubic (s : ℝ) (z : Plane) : Plane :=
  combine (lastTerm 0 (-1) 21 20 1 s z.1 (back z))
    (lastTerm 1 0 7 8 1 s z.1 (back z))
    (lastTerm (-1) 1 7 20 27 s z.1 (back z))

theorem cubic_cont (z : Plane) :
    ContinuousAt (fun p : Plane × ℝ => cubic p.2 p.1) (z,0) := by
  let f (p : Plane × ℝ) := ((p.1.1,back p.1),p.2)
  have hc : ContinuousAt f (z,0) := by unfold f back; fun_prop
  have ha (u v c d k : ℝ) (h : c+d+k ≠ 0) : ContinuousAt
      (fun p : Plane × ℝ => lastTerm u v c d k p.2 p.1.1 (back p.1)) (z,0) :=
    (last_continuous u v c d k h z.1 (back z)).comp (f := f) (x := (z,0)) hc
  have h₁ := ha 0 (-1) 21 20 1 (by norm_num)
  have h₂ := ha 1 0 7 8 1 (by norm_num)
  have h₃ := ha (-1) 1 7 20 27 (by norm_num)
  unfold cubic combine
  fun_prop

theorem cubic_zero (z : Plane) : cubic 0 z = cube z := by
  ext <;> simp only [cubic,combine,lastTerm,tailTerm,lead,nextTerm,den,zero_mul,
    Real.exp_zero,remainder_zero,quotient_zero,back,cube] <;> ring

theorem scaled_expansion (s : ℝ) (z : Plane) :
    scaled s z = spin (1/18) z + s • quad z + s^2 • (cubic s z - z) := by
  unfold scaled
  rw [ratio_identity 0 (-1) 21 20 1 (by norm_num) (by unfold den; positivity),
    ratio_identity 1 0 7 8 1 (by norm_num) (by unfold den; positivity),
    ratio_identity (-1) 1 7 20 27 (by norm_num) (by unfold den; positivity)]
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,combine,lead,nextTerm,cubic,spin,quad,back] <;> ring

theorem scaled_zero : scaled 0 = spin (1/18) := by
  ext z <;> simp [scaled_expansion]

theorem scaled_cont (z : Plane) :
    ContinuousAt (fun p : Plane × ℝ => scaled p.2 p.1) (z,0) := by
  simp_rw [scaled_expansion]
  have h := cubic_cont z
  unfold spin quad
  fun_prop

end CQL.Examples.BalancedExample
