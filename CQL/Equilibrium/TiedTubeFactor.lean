module

public import CQL.Equilibrium.TiedEstimates

/-! December 24, Appendix B.6, lines 3452–3464, physical pp. 69–70.
Factoring the focal logit by the same number on every incident menu preserves
all minimizing labels, even if they are perturbed to different scores. -/

@[expose] public section
noncomputable section
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {a : Selector T.support} {u : Valuation S} {r η C A : ℝ}

/-- The factor on the closest menus is a product of the winner's choice
probability and a perturbation exponential. On any other incident menu there is
also a strict center loss penalty. The reference score is the smallest winning
score over menus containing s. -/
theorem tube_factorization (T : ReducedTree S) (u v : Valuation S) (β : Sensitivity)
    (s : S) (ω : Menu T.support) (hs : s ∈ ω.val) (b : S) (hb : b ∈ ω.val) :
    let ℓ := minimumMenuLoss T u s + u s
    Real.exp ((β : ℝ) * (ℓ - v s)) * logit β v ω.val s =
      Real.exp ((β : ℝ) * (ℓ - u b)) * Real.exp ((β : ℝ) * (u b - v b)) *
        logit β v ω.val b := by
  dsimp only
  rw [logit_of_mem _ _ hs, logit_of_mem _ _ hb, ← mul_div_assoc, ← mul_div_assoc,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Uniform error of the scaled incidence probability on the closest set,
and the sharper unscaled exponential order outside it. The smallness condition
on A β exp(−βη) holds on a common tail for each fixed A. -/
theorem TiedBounds.tube_factor_error (h : TiedBounds T u a r η C)
    (ha : IsStrictSelector T.support u a) (β : Sensitivity)
    (hsmall : A * (β : ℝ) * Real.exp (-((β : ℝ) * η)) ≤ 1)
    (v : Valuation S) (hv : v ∈ Metric.closedBall u r)
    (hw : ∀ i ∈ WinningClasses a, |v i - u i| ≤ A * Real.exp (-((β : ℝ) * η)))
    (s : S) (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) :
    let E := Real.exp (-((β : ℝ) * η))
    let ℓ := minimumMenuLoss T u s + u s
    let F := Real.exp ((β : ℝ) * (ℓ - v s)) * logit β v ω.val s
    (ω ∈ closestMenus T u s → |F - 1| ≤ (Fintype.card S : ℝ) * E + 2 * (A * β * E)) ∧
    (ω ∉ closestMenus T u s → 0 < F ∧ F ≤ 3 * E) := by
  let E := Real.exp (-((β : ℝ) * η))
  let ℓ := minimumMenuLoss T u s + u s
  let b := (a ω).val
  let x := (β : ℝ) * (u b - v b)
  let q := logit β v ω.val b
  have hs := mem_menusFor.mp hω
  have hx : |x| ≤ A * β * E := by
    unfold x
    rw [abs_mul, abs_of_nonneg β.coe_nonneg, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hw b ⟨ω, rfl⟩) β.coe_nonneg).trans_eq
      (by dsimp [E]; ring)
  have htilt : |Real.exp x - 1| ≤ 2 * (A * β * E) :=
    (Real.abs_exp_sub_one_le (hx.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hq : q ≤ 1 := logit_le_one _ _ _ _
  have hq₀ : 0 ≤ q := logit_nonneg _ _ _ _
  have hc : ω ∈ closestMenus T u s ↔ u b = ℓ := by
    rw [mem_closestMenus_iff_eq_minimumMenuLoss T u hs, ha.menuMax_eq, sub_eq_iff_eq_add]
  have factor : Real.exp ((β : ℝ) * (ℓ - v s)) * logit β v ω.val s =
      Real.exp ((β : ℝ) * (ℓ - u b)) * Real.exp x * q :=
    tube_factorization T u v β s ω hs b (a ω).property
  constructor
  · intro hm
    have hwin : |q - 1| ≤ (Fintype.card S : ℝ) * E := by
      simpa only [ite_true] using ha.logit_winner_error (h.gaps v hv) β ω (a ω).val
    change |Real.exp ((β : ℝ) * (ℓ - v s)) * logit β v ω.val s - 1| ≤ _
    rw [factor, hc.mp hm, sub_self, mul_zero, Real.exp_zero, one_mul]
    calc
      _ = |(q - 1) + (Real.exp x - 1) * q| := by congr 1; ring
      _ ≤ |q - 1| + |(Real.exp x - 1) * q| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hq₀]
        exact add_le_add hwin ((mul_le_of_le_one_right (abs_nonneg _) hq).trans htilt)
  · intro hm
    have hle : ℓ ≤ u b := by
      have hmin : minimumMenuLoss T u s ≤ menuMax T.support u ω - u s :=
        Finset.inf'_le _ hω
      rw [ha.menuMax_eq] at hmin
      exact (le_sub_iff_add_le.mp hmin)
    have hlt : ℓ < u b := lt_of_le_of_ne hle fun heq => hm (hc.mpr heq.symm)
    have gap : η ≤ u b - ℓ := by
      obtain ⟨ν, hν⟩ := closestMenus_nonempty T u s
      have hν' := (mem_closestMenus_iff_eq_minimumMenuLoss T u
        (mem_menusFor.mp (Finset.mem_filter.mp hν).1)).mp hν
      rw [ha.menuMax_eq, sub_eq_iff_eq_add] at hν'
      have hℓ : u (a ν).val = ℓ := hν'
      rw [← hℓ] at hlt ⊢
      exact h.gaps u (Metric.mem_closedBall_self h.radius_pos.le) _ _ hlt
    have hpen : Real.exp ((β : ℝ) * (ℓ - u b)) ≤ E := by
      apply Real.exp_le_exp.mpr
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) β.coe_nonneg
    have hexp : Real.exp x ≤ 3 := by linarith [(abs_le.mp htilt).2]
    refine ⟨mul_pos (Real.exp_pos _) ((logit_pos_iff _ _ _ _).mpr hs), ?_⟩
    change Real.exp ((β : ℝ) * (ℓ - v s)) * logit β v ω.val s ≤ _
    rw [factor]
    exact (mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hq).trans
      ((mul_le_mul hpen hexp (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_comm E 3))

end CQL
