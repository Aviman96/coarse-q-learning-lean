module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A comparison estimate for a damped vector equation

Theorem D.2, Appendix D, lines 1871–1892 and 1928–1950 (physical PDF pp. 70–71).
A scalar integrating factor and a strict comparison at contact give the
exact bound, without differentiating a sup norm at ties.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If adding μ times the state to the derivative has growth at most μ−a,
up to forcing bounded by B exp(−at), the error decays with the resonant factor t. -/
theorem norm_le_exp_of_shifted_deriv_le {u du : ℝ → E} {μ a B t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (du s) (Icc 0 t) s)
    (hb : ∀ s ∈ Icc 0 t, ‖du s + μ • u s‖ ≤ (μ-a)*‖u s‖ + B*Real.exp (-a*s)) :
    ‖u t‖ ≤ Real.exp (-a*t) * (‖u 0‖ + B*t) := by
  let W (s : ℝ) := Real.exp (μ*s) • u s
  let dW (s : ℝ) := Real.exp (μ*s) • (du s + μ • u s)
  have hexp (c s : ℝ) : HasDerivAt (fun j => Real.exp (c*j)) (Real.exp (c*s)*c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).exp
  have hW (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt W (dW s) (Icc 0 t) s := by
    simpa [W,dW,smul_add,smul_smul] using (hexp μ s).hasDerivWithinAt.fun_smul (hu s hs)
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖dW s‖ ≤ (μ-a)*‖W s‖ + B*Real.exp ((μ-a)*s) := by
    simp only [W,dW,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (μ*s)*((μ-a)*‖u s‖+B*Real.exp (-a*s)) :=
        mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
      _ = _ := by rw [show (μ-a)*s = μ*s + -a*s by ring,Real.exp_add]; ring
  have hε (ε : ℝ) (hε : 0 < ε) :
      ‖W t‖ ≤ Real.exp ((μ-a)*t) * (‖u 0‖ + (B+ε)*t) := by
    let R (s : ℝ) := Real.exp ((μ-a)*s) * (‖u 0‖ + (B+ε)*s)
    have dR (s : ℝ) : HasDerivAt R ((μ-a)*R s + (B+ε)*Real.exp ((μ-a)*s)) s := by
      apply ((hexp (μ-a) s).mul (((hasDerivAt_id s).const_mul (B+ε)).const_add ‖u 0‖)).congr_deriv
      dsimp [R]
      ring
    apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn hW)
      (fun s hs => (hW s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (B := R) (by simp [W,R]) dR _ ⟨ht,le_rfl⟩
    intro s hs hcontact
    have h1 := hder s (Ico_subset_Icc_self hs)
    rw [hcontact] at h1
    exact h1.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hε) (Real.exp_pos _)) _)
  have hWlim : ‖W t‖ ≤ Real.exp ((μ-a)*t)*(‖u 0‖+B*t) := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun _ => ‖W t‖)
      (g := fun ε => Real.exp ((μ-a)*t)*(‖u 0‖+(B+ε)*t)) tendsto_const_nhds
    · have hc : Continuous (fun ε : ℝ => Real.exp ((μ-a)*t)*(‖u 0‖+(B+ε)*t)) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x := 0) (s := Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with ε h using hε ε h
  simp only [W,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hWlim
  apply le_of_mul_le_mul_left (a := Real.exp (μ*t)) _ (Real.exp_pos _)
  rw [← mul_assoc,← Real.exp_add]
  simpa only [show μ*t + -a*t = (μ-a)*t by ring] using hWlim

end CQL
