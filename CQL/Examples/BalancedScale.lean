module

public import CQL.Examples.BalancedRatio
public import CQL.Math.SmallCycle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Scaling the exact balanced gap field

December I.1, pp. 149–150. Set ε = s². The change back to the
original gap coordinates sends (u,w) to s (u,(7u+21w)/16).
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open PlanarReturn Real

def back (z : Plane) := (7*z.1+21*z.2)/16
def fromScaled (s : ℝ) (z : Plane) : Plane := (s*z.1,s*back z)

def combine (a b c : ℝ) : Plane := (a-c,-(a-c)/3 + 16*(b-c)/21)

def scaled (s : ℝ) (z : Plane) : Plane :=
  combine (ratio 0 (-1) 21 20 1 s z.1 (back z))
    (ratio 1 0 7 8 1 s z.1 (back z))
    (ratio (-1) 1 7 20 27 s z.1 (back z)) - s^2 • z

theorem scaled_smooth (s : ℝ) : ContDiff ℝ 1 (scaled s) := by
  have hq : ContDiff ℝ 1 (quotient s) := by
    by_cases h : s = 0
    · rw [h,show quotient 0 = id from funext quotient_zero]
      exact contDiff_id
    · rw [show quotient s = fun x => (exp (s*x)-1)/s from funext (quotient_of_ne h)]
      fun_prop
  unfold scaled combine ratio den back
  fun_prop (disch := first | positivity | intro; positivity)

theorem scaled_identity (s : ℝ) (z : Plane) :
    fromScaled s (scaled s z) = gapField (fromScaled s z) - s^2 • fromScaled s z := by
  have h₁ : s * ratio 0 (-1) 21 20 1 s z.1 (back z) = g1 (fromScaled s z) := by
    simp only [ratio,den,g1,fromScaled,← mul_div_assoc]
    congr 1
    linarith [quotient_exp s (back z)]
  have h₂ : s * ratio 1 0 7 8 1 s z.1 (back z) = g2 (fromScaled s z) := by
    simp only [ratio,den,g2,fromScaled,← mul_div_assoc]
    congr 1
    linarith [quotient_exp s z.1]
  have h₃ : s * ratio (-1) 1 7 20 27 s z.1 (back z) = g3 (fromScaled s z) := by
    simp only [ratio,den,g3,fromScaled,← mul_div_assoc]
    congr 1
    linarith [quotient_exp s (back z),quotient_exp s z.1]
  unfold gapField
  rw [← h₁,← h₂,← h₃]
  ext <;> simp only [fromScaled,scaled,combine,back,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem gap_cycle {s : ℝ} (hs : 0 < s) (h : Cycle (scaled s)) :
    Cycle (fun x => gapField x - s^2 • x) := by
  obtain ⟨z,hz,⟨T,ht,hp⟩,q,hq⟩ := h
  refine ⟨fun t => fromScaled s (z t),?_,⟨T,ht,fun t => congrArg (fromScaled s) (hp t)⟩,q,?_⟩
  · intro t
    change HasDerivAt _ (gapField (fromScaled s (z t)) - s^2 • fromScaled s (z t)) t
    rw [← scaled_identity]
    have h₁ := hasFDerivAt_fst.comp_hasDerivAt t (hz t)
    have h₂ := hasFDerivAt_snd.comp_hasDerivAt t (hz t)
    exact (h₁.const_mul s).prodMk ((((h₁.const_mul 7).add (h₂.const_mul 21)).div_const 16).const_mul s)
  · intro he
    have h₁ := mul_left_cancel₀ hs.ne' (show s*(z q).1 = s*(z 0).1 from congrArg Prod.fst he)
    have h₂ := mul_left_cancel₀ hs.ne' (show s*back (z q) = s*back (z 0) from congrArg Prod.snd he)
    apply hq
    unfold back at h₂
    exact Prod.ext h₁ (by linarith)

end CQL.Examples.BalancedExample
