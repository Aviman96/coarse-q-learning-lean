module

public import CQL.LogitEntropy.Objective

/-! # The optimizer and its value at strictly positive sensitivity -/

@[expose] public section
noncomputable section

namespace CQL.LogitEntropy

variable {S : Type*} [DecidableEq S] {w : Finset S} {p : S → ℝ}
  {β : Sensitivity} (v : Valuation S)

theorem upper (hw : w.Nonempty) (hb : 0 < (β : ℝ)) (hp : Row w p) :
    net β v w p ≤ potential β v w / β ∧
    (net β v w p = potential β v w / β ↔ p = logit β v w) := by
  have g := gibbs hp (logit_row hw β v) (fun s hs => (logit_pos_iff β v w s).mpr hs)
  rw [← objective_gap v hb hp] at g
  constructor
  · rw [le_div_iff₀ hb, mul_comm]
    exact sub_nonneg.mp g.1
  · rw [eq_div_iff hb.ne', mul_comm, eq_comm, ← sub_eq_zero]
    exact g.2

theorem attained (hw : w.Nonempty) (hb : 0 < (β : ℝ)) :
    net β v w (logit β v w) = potential β v w / β :=
  (upper v hw hb (logit_row hw β v)).2.mpr rfl

/-- The scaled objective shortfall equals relative entropy from logit. -/
theorem loss (hw : w.Nonempty) (hb : 0 < (β : ℝ)) (hp : Row w p) :
    (β : ℝ) * (net β v w (logit β v w) - net β v w p) =
      relative w p (logit β v w) := by
  rw [mul_sub, attained v hw hb, mul_div_cancel₀ _ hb.ne', objective_gap v hb hp]

theorem optimal_iff (hw : w.Nonempty) (hb : 0 < (β : ℝ)) (hp : Row w p) :
    (∀ q, Row w q → net β v w q ≤ net β v w p) ↔ p = logit β v w := by
  constructor
  · intro h
    apply (upper v hw hb hp).2.mp
    refine le_antisymm (upper v hw hb hp).1 ?_
    rw [← attained v hw hb]
    exact h _ (logit_row hw β v)
  · rintro rfl q hq
    rw [attained v hw hb]
    exact (upper v hw hb hq).1

theorem unique_optimizer (hw : w.Nonempty) (hb : 0 < (β : ℝ)) :
    ∃! p, Row w p ∧ ∀ q, Row w q → net β v w q ≤ net β v w p := by
  have h := logit_row hw β v
  exact ⟨_, ⟨h, (optimal_iff v hw hb h).mpr rfl⟩,
    fun _ e => (optimal_iff v hw hb e.1).mp e.2⟩

/-- For a fixed choice, a higher positive sensitivity reduces the penalty
strictly unless the choice is uniform. -/
theorem cost_comparison (hw : w.Nonempty) (hp : Row w p) {γ : Sensitivity}
    (hb : 0 < (β : ℝ)) (h : (β : ℝ) < γ) :
    1 / (γ : ℝ) * cost w p ≤ 1 / (β : ℝ) * cost w p ∧
      (1 / (γ : ℝ) * cost w p = 1 / (β : ℝ) * cost w p ↔ p = logit 0 v w) := by
  have hlt : 1 / (γ : ℝ) < 1 / (β : ℝ) := one_div_lt_one_div_of_lt hb h
  obtain ⟨hn, hz⟩ := cost_nonneg v hw hp
  refine ⟨mul_le_mul_of_nonneg_right hlt.le hn, ?_⟩
  rcases hn.eq_or_lt with he|hg
  · rw [← he, mul_zero, mul_zero]
    exact iff_of_true rfl (hz.mp he.symm)
  · exact iff_of_false (mul_lt_mul_of_pos_right hlt hg).ne (mt hz.mpr hg.ne')

end CQL.LogitEntropy
