module

public import CQL.Examples.RobustTree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Positivity on the full feasible plane

Even outside the binary square, all three frequencies have the
same scalar relaxation equation with strictly positive inputs.
Multiplication by the exponential proves positivity without
assuming in advance that the denominators stay nonzero.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {p : ℝ → ℝ × ℝ}

theorem Θ.freq_filter (θ : Θ) (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (s : Classes) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => θ.freq (p r) s)
      (θ.freq (shares β (θ.values (p t))) s - θ.freq (p t) s) (Ici 0) t := by
  let d := shares β (θ.values (p t))
  have hq : HasDerivWithinAt (fun u => (p u).1) (d.1 - (p t).1) (Ici 0) t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t (hp t ht)
  have hr : HasDerivWithinAt (fun u => (p u).2) (d.2 - (p t).2) (Ici 0) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p t)).comp_hasDerivWithinAt t (hp t ht)
  fin_cases s
  · convert hq.const_mul θ.a using 1 <;> try rfl
    exact (mul_sub _ _ _).symm
  · convert ((hq.const_sub 1).const_mul θ.a).add
      ((hr.const_sub 1).const_mul θ.b) using 1 <;> try rfl
    dsimp [Θ.freq,Θ.X,Θ.Y,d]
    ring
  · convert (hr.const_mul θ.b).const_add θ.c using 1 <;> try rfl
    dsimp [Θ.freq,d]
    ring

theorem Θ.stays_feasible (θ : Θ) (hp : IsIntegralCurveOn p (fun _ => θ.field β) (Ici 0))
    (h₀ : ∀ s, 0 < θ.freq (p 0) s) (t : ℝ) (ht : 0 ≤ t) (s : Classes) :
    0 < θ.freq (p t) s := by
  let F (u : ℝ) := Real.exp u * θ.freq (p u) s
  let G (u : ℝ) := Real.exp u * θ.freq (shares β (θ.values (p u))) s
  have hd (u : ℝ) (hu : u ∈ Ici (0:ℝ)) : HasDerivWithinAt F (G u) (Ici 0) u := by
    apply ((Real.hasDerivAt_exp u).hasDerivWithinAt.mul (θ.freq_filter hp s u hu)).congr_deriv
    dsimp [G]
    ring
  have hm : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset) ?_
    exact fun x _ => mul_nonneg (Real.exp_pos _).le (θ.freq_pos (shares_mem _ _) _).le
  have hh : 0 < F 0 := mul_pos (Real.exp_pos _) (h₀ s)
  exact pos_of_mul_pos_right (hh.trans_le (hm (mem_Ici.mpr le_rfl) ht ht)) (Real.exp_pos t).le

end CQL.Cycling.Robust
