module

public import CQL.Avoidance.Discrete

/-!
# Discrete resolvent estimate independent of the window length

Iterate the scalar maximum estimate with the algebraic multiplicities
of the characteristic roots. Boundary values at both ends are allowed.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Polynomial Set Isolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Accept (r : Multiset ℂ) (α a : ℝ) : Prop :=
  ∀ z ∈ r, Damped (z + (α : ℂ)) a

theorem finite_factors (A : Module.End ℝ E) (r : Multiset ℂ) (α : ℝ)
    (hr : ∀ z ∈ r, z.re + α ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε R : ℝ} {b : ℕ → ℝ} {T : ℕ} {w : ℕ → E},
      Discrete A α ε b T w → 0 ≤ ε → ‖w 0‖ ≤ R → ‖w T‖ ≤ R →
      (∀ k < T, Accept r α (b k)) → ∀ L : Obs E, aeval (pull A) (factors r) L = 0 →
        ∀ x ≤ T, ‖L (w x)‖ ≤ B * ‖L‖ * (R + ε) := by
  induction r using Multiset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,?_⟩
    intro ε R b T w _ _ _ _ _ L hL x _
    have hz : L = 0 := by simpa [factors] using hL
    simp [hz]
  | cons z r ih =>
    have hz := hr z (Multiset.mem_cons_self _ _)
    have hpos := half_pos (abs_pos.mpr hz)
    obtain ⟨B,hB,h⟩ := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu))
    let M := ‖LinearMap.toContinuousLinearMap A‖ + ‖z‖
    have hm : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
    let D := (B * M + 1) / (|z.re + α|/2)
    refine ⟨max 1 D,le_trans zero_le_one (le_max_left _ _),?_⟩
    intro ε R b T w hw he h0 hT hd L hL x hx
    have hr' := (norm_nonneg _).trans h0
    by_cases hsmall : ‖L (w x)‖ ≤ ‖L‖ * R
    · exact hsmall.trans (mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
        (le_add_of_nonneg_right he) hr' (by positivity))
    have hh := h hw he h0 hT (fun k hk u hu => hd k hk u (Multiset.mem_cons_of_mem hu)) _
      (remove_factor A L z r hL)
    have hend (j : ℕ) (hj : ‖w j‖ ≤ R) : ‖L (w j)‖ < ‖L (w x)‖ :=
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))).trans_lt
        (not_le.mp hsmall)
    have hu := mode_bound hw L z (fun k hk => hd k hk _ (Multiset.mem_cons_self _ _))
      hh hx hz (hend 0 h0) (hend T hT)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right 1 D) (norm_nonneg L)) (add_nonneg hr' he))
    apply le_of_mul_le_mul_left _ hpos
    refine hu.trans ?_
    have hf : ‖pull A L - z • L‖ ≤ M * ‖L‖ := factor_norm A z L
    calc
      _ ≤ B * (M * ‖L‖) * (R + ε) + ‖L‖ * (R + ε) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hB)
          (by positivity)) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr')
            (norm_nonneg _))
      _ = _ := by unfold D; field_simp

theorem discrete_bound (A : Module.End ℝ E) (α : ℝ)
    (ha : ∀ z ∈ A.charpoly.aroots ℂ, z.re + α ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε R : ℝ} {b : ℕ → ℝ} {T : ℕ} {w : ℕ → E},
      Discrete A α ε b T w → 0 ≤ ε → ‖w 0‖ ≤ R → ‖w T‖ ≤ R →
      (∀ k < T, Accept (A.charpoly.aroots ℂ) α (b k)) →
        ∀ x ≤ T, ‖w x‖ ≤ B * (R + ε) := by
  obtain ⟨B,hB,h⟩ := finite_factors A _ α ha
  refine ⟨B * ‖Complex.ofRealCLM‖ + 1,by positivity,?_⟩
  intro ε R b T w hw he h0 hT hd x hx
  have hr := (norm_nonneg _).trans h0
  obtain ⟨g,hg,hgx⟩ := exists_dual_vector'' ℝ (w x)
  let L : Obs E := Complex.ofRealCLM.comp g
  have hn : ‖L‖ ≤ ‖Complex.ofRealCLM‖ :=
    (Complex.ofRealCLM.opNorm_comp_le g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)
  have heq : ‖L (w x)‖ = ‖w x‖ := by
    change ‖(g (w x) : ℂ)‖ = _
    rw [show g (w x) = ‖w x‖ from hgx, Complex.norm_real, norm_norm]
  have hv := h hw he h0 hT hd L (by rw [factors_action]; rfl) x hx
  rw [heq] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hn hB).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

end CQL.Avoidance
