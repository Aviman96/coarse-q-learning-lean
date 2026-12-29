module

public import CQL.Math.LinearWindow
public import CQL.Math.UniformIsolation

/-!
# Weighted finite-window estimates for one linear observation

The terminal bound will only be used when a growing mode occurs.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Window (A : Module.End ℝ E) (α ε T : ℝ) (w : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ e : E, ‖e‖ ≤ ε ∧
    HasDerivWithinAt w (A (w t) + α • w t + e) (Icc 0 T) t

variable {A : Module.End ℝ E} {α ε T : ℝ} {w : ℝ → E}

theorem Window.continuous (h : Window A α ε T w) : ContinuousOn w (Icc 0 T) := by
  intro t ht
  obtain ⟨e,_,hder⟩ := h t ht
  exact hder.continuousWithinAt

variable [FiniteDimensional ℝ E]

theorem mode_bound (h : Window A α ε T w) (L : Obs E) (z : ℂ)
    {M : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖(pull A L - z • L) (w s)‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 T)
    (hs : (z.re + α < 0 ∧ ‖L (w 0)‖ < ‖L (w x)‖) ∨
      (0 < z.re + α ∧ ‖L (w T)‖ < ‖L (w x)‖)) :
    |z.re + α| * ‖L (w x)‖ ≤ M + ‖L‖ * ε := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩
    (L.continuous.comp_continuousOn h.continuous).norm
  have hc : ‖L (w x)‖ ≤ ‖L (w t)‖ := hm hx
  obtain ⟨e,he,hd⟩ := h t ht
  have hp := scalar_window (z := z + (α : ℂ)) ht
    (L.hasFDerivAt.comp_hasDerivWithinAt t hd)
    (fun s hu => pow_le_pow_left₀ (norm_nonneg _) (hm hu) _) (by
      rw [Complex.add_re, Complex.ofReal_re]
      rcases hs with ⟨hz,hx'⟩ | ⟨hz,hx'⟩
      · exact Or.inl ⟨hz,lt_of_le_of_ne ht.1
          (fun heq => (ne_of_lt (hx'.trans_le hc)) (congrArg (fun u => ‖L (w u)‖) heq))⟩
      · exact Or.inr ⟨hz,lt_of_le_of_ne ht.2
          (fun heq => (ne_of_lt (hx'.trans_le hc)) (congrArg (fun u => ‖L (w u)‖) heq.symm))⟩)
  change |(z + (α : ℂ)).re| * ‖L (w t)‖ ≤
    ‖L (A (w t) + α • w t + e) - (z + (α : ℂ)) * L (w t)‖ at hp
  have hid : L (A (w t) + α • w t + e) - (z + (α : ℂ)) * L (w t) =
      (pull A L - z • L) (w t) + L e := by
    rw [map_add,map_add,map_smul,Complex.real_smul,sub_apply,
      smul_apply,pull_apply,smul_eq_mul]
    ring
  rw [Complex.add_re, Complex.ofReal_re,hid] at hp
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
    (hp.trans ((norm_add_le _ _).trans (add_le_add (hb t ht)
      ((L.le_opNorm e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))))

end CQL.LinearStability
