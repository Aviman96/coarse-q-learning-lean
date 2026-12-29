module

public import CQL.Examples.BalancedMeans
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The gap coordinates and their inverse

December 24, Appendix I.1, physical pp. 149–150, lines 9497–9508 and
9533–9536. The planar path uses time τ = βt. The third valuation always
uses the original normalized clock t.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Set

variable (β : Sensitivity)

/-- Read the scaled valuation gaps on the faster clock. -/
def project (v : ℝ → Valuation (Fin 3)) (τ : ℝ) : ℝ × ℝ :=
  gaps β (v (τ / β))

/-- Recover all three valuations in physical time. -/
def reconstruct (z : ℝ → ℝ × ℝ) (w : ℝ → ℝ) (t : ℝ) : Valuation (Fin 3) :=
  ![w t + (z (β*t)).1 / β, w t + (z (β*t)).2 / β, w t]

variable (hβ : 0 < (β : ℝ))

include hβ in
theorem gaps_reconstruct (z : ℝ → ℝ × ℝ) (w : ℝ → ℝ) (t : ℝ) :
    gaps β (reconstruct β z w t) = z (β * t) := by
  apply Prod.ext <;> simp [gaps,reconstruct,mul_div_cancel₀ _ hβ.ne']

include hβ in
theorem project_reconstruct (z : ℝ → ℝ × ℝ) (w : ℝ → ℝ) :
    project β (reconstruct β z w) = z := by
  funext τ
  rw [project,gaps_reconstruct β hβ,mul_div_cancel₀ _ hβ.ne']

include hβ in
theorem reconstruct_project (v : ℝ → Valuation (Fin 3)) :
    reconstruct β (project β v) (fun u => v u 2) = v := by
  funext t i
  fin_cases i <;> simp [reconstruct,project,gaps,mul_div_cancel_left₀ _ hβ.ne']

include hβ in
theorem normalized_of_gap (z : ℝ → ℝ × ℝ) (w : ℝ → ℝ)
    (hz : ∀ τ, HasDerivAt z (gapField (z τ) - (1 / (β : ℝ)) • z τ) τ)
    (hw : ∀ t, HasDerivAt w (g3 (z (β*t)) - w t) t) :
    IsNormalizedTrajectoryOn tree β (reconstruct β z w) univ := by
  intro t _
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := z (β*t))).comp_hasDerivAt (β*t) (hz (β*t))
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := z (β*t))).comp_hasDerivAt (β*t) (hz (β*t))
  change HasDerivAt (fun u => (z u).1)
      (g1 (z (β*t)) - g3 (z (β*t)) - (1/(β : ℝ)) * (z (β*t)).1) (β*t) at hx
  change HasDerivAt (fun u => (z u).2)
      (g2 (z (β*t)) - g3 (z (β*t)) - (1/(β : ℝ)) * (z (β*t)).2) (β*t) at hy
  have ht := (hasDerivAt_id' t).const_mul (β : ℝ)
  simp only [hasDerivWithinAt_univ,normalizedDrift,assessment_eq,gaps_reconstruct β hβ]
  apply hasDerivAt_pi.mpr
  intro s
  fin_cases s
  · apply ((hw t).add ((hx.comp t ht).div_const (β : ℝ))).congr_deriv
    dsimp [reconstruct]
    field_simp
    ring
  · apply ((hw t).add ((hy.comp t ht).div_const (β : ℝ))).congr_deriv
    dsimp [reconstruct]
    field_simp
    ring
  · exact hw t

include hβ in
/-- On the whole real axis, the undilated normalized system is precisely
the rescaled planar equation and the scalar physical-time filter. -/
theorem normalized_iff (v : ℝ → Valuation (Fin 3)) :
    IsNormalizedTrajectoryOn tree β v univ ↔
      (∀ τ, HasDerivAt (project β v)
        (gapField (project β v τ) - (1 / (β : ℝ)) • project β v τ) τ) ∧
      (∀ t, HasDerivAt (fun u => v u 2)
        (g3 (project β v (β*t)) - v t 2) t) := by
  constructor
  · intro hv
    have d (t : ℝ) (i : Fin 3) : HasDerivAt (fun u => v u i)
        (assessment tree β (v t) i - v t i) t :=
      hasDerivAt_pi.mp (hasDerivWithinAt_univ.mp (hv t (mem_univ t))) i
    constructor
    · intro τ
      have ht := (hasDerivAt_id' τ).div_const (β : ℝ)
      have hd := d (τ/β)
      have hx := ((hd 0).sub (hd 2)).const_mul (β : ℝ)
      have hy := ((hd 1).sub (hd 2)).const_mul (β : ℝ)
      apply ((hx.comp τ ht).prodMk (hy.comp τ ht)).congr_deriv
      rw [assessment_eq]
      apply Prod.ext <;> dsimp [gapField,project,gaps] <;> field_simp <;> ring
    · intro t
      rw [project,mul_div_cancel_left₀ _ hβ.ne']
      have he := d t 2
      rw [assessment_eq] at he
      exact he
  · rintro ⟨hz,hw⟩
    rw [← reconstruct_project β hβ v]
    exact normalized_of_gap β hβ _ _ hz hw

end CQL.Examples.BalancedExample
