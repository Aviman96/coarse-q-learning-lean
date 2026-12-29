module

public import CQL.Avoidance.Scalar

/-!
# An Euler window observed through a complex linear functional

At a maximum of a mode, use the preceding step for negative real part
and the following step for positive real part. Both endpoints are retained.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Discrete (A : Module.End ℝ E) (α ε : ℝ) (b : ℕ → ℝ) (T : ℕ) (w : ℕ → E) : Prop where
  pos : ∀ k < T, 0 < b k
  step : ∀ k < T, ∃ e : E, ‖e‖ ≤ ε ∧
    w (k+1) = w k + b k • (A (w k) + α • w k + e)

variable {A : Module.End ℝ E} {α ε : ℝ} {b : ℕ → ℝ} {T : ℕ} {w : ℕ → E}
    [FiniteDimensional ℝ E]

theorem Discrete.test (h : Discrete A α ε b T w) (L : Obs E) (z : ℂ)
    {M : ℝ} (hb : ∀ s ≤ T, ‖(pull A L - z • L) (w s)‖ ≤ M)
    {k : ℕ} (hk : k < T) :
    ∃ r : ℂ, ‖r‖ ≤ M + ‖L‖ * ε ∧
      L (w (k+1)) = (1 + (b k : ℂ) * (z + (α : ℂ))) * L (w k) + (b k : ℂ) * r := by
  obtain ⟨e,he,hs⟩ := h.step k hk
  refine ⟨(pull A L - z • L) (w k) + L e,(norm_add_le _ _).trans (add_le_add (hb k hk.le)
    ((L.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))),?_⟩
  rw [hs,map_add,map_smul,map_add,map_add,map_smul,Complex.real_smul,Complex.real_smul,
    sub_apply,smul_apply,pull_apply,smul_eq_mul]
  ring

theorem mode_bound (h : Discrete A α ε b T w) (L : Obs E) (z : ℂ)
    (hd : ∀ k < T, Damped (z + (α : ℂ)) (b k))
    {M : ℝ} (hb : ∀ s ≤ T, ‖(pull A L - z • L) (w s)‖ ≤ M)
    {x : ℕ} (hx : x ≤ T) (hz : z.re + α ≠ 0)
    (hi : ‖L (w 0)‖ < ‖L (w x)‖) (hf : ‖L (w T)‖ < ‖L (w x)‖) :
    |z.re + α|/2 * ‖L (w x)‖ ≤ M + ‖L‖ * ε := by
  obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (Finset.range (T+1)) (fun k => ‖L (w k)‖)
    ⟨x,Finset.mem_range.mpr (Nat.lt_succ_of_le hx)⟩
  have ht' : t ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hc (k : ℕ) (hk : k ≤ T) : ‖L (w k)‖ ≤ ‖L (w t)‖ :=
    hm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hs : (z + (α : ℂ)).re = z.re + α := by simp
  have he (k : ℕ) (hk : k < T)
      (he' : ((z + (α : ℂ)).re < 0 ∧ ‖L (w k)‖ ≤ ‖L (w (k+1))‖) ∨
        (0 < (z + (α : ℂ)).re ∧ ‖L (w (k+1))‖ ≤ ‖L (w k)‖)) :
      |z.re + α|/2 * max ‖L (w k)‖ ‖L (w (k+1))‖ ≤ M + ‖L‖ * ε := by
    obtain ⟨e,he,hstep⟩ := h.test L z hb hk
    simpa only [hs] using scalar_step (h.pos k hk) (hd k hk) hstep he he'
  refine (mul_le_mul_of_nonneg_left (hc x hx) (half_pos (abs_pos.mpr hz)).le).trans ?_
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hne : t ≠ 0 := fun h0 => (hi.trans_le (hc x hx)).ne (by rw [h0])
    cases t with
    | zero => exact (hne rfl).elim
    | succ k =>
      have hk : k < T := ht'
      have hkt := hc k hk.le
      simpa only [max_eq_right hkt] using he k hk (Or.inl ⟨by rwa [hs],hkt⟩)
  · have hne : t ≠ T := fun ht0 => (hf.trans_le (hc x hx)).ne (by rw [ht0])
    have hl := lt_of_le_of_ne ht' hne
    have hu := hc (t+1) hl
    simpa only [max_eq_left hu] using he t hl (Or.inr ⟨by rwa [hs],hu⟩)

end CQL.Avoidance
