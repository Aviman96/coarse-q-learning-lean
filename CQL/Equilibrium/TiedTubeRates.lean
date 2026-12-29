module

public import CQL.Equilibrium.TiedTubeFactor

/-! December 24, line 634 and Appendix B.6, lines 3452–3464,
physical pp. 16–17 and 69–70. Uniform quantitative estimates throughout
the shrinking winner tube. -/

@[expose] public section
noncomputable section
open Filter
open scoped BigOperators Topology
namespace CQL

private theorem ratio_error_of_scaled_bounds {c x y d : ℝ} (hc : 0 < c) (hd : d ≤ 1 / 2)
    (hx : |c * x - 1| ≤ d) (hy : |c * y - 1| ≤ d) : |x / y - 1| ≤ 4 * d := by
  have hd₀ := (abs_nonneg _).trans hx
  have hlow : 1 / 2 ≤ c * y := by linarith [(abs_le.mp hy).1]
  have hpos : 0 < c * y := lt_of_lt_of_le (by norm_num) hlow
  rw [← mul_div_mul_left x y hc.ne', div_sub_one hpos.ne', abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos]
  rw [abs_sub_comm] at hy
  exact (abs_sub_le (c * x) 1 (c * y)).trans ((add_le_add hx hy).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hlow hd₀]))

/-- The extra factor of sensitivity still leaves a vanishing exponential error. -/
theorem tendsto_tube_rate {η : ℝ} (hη : 0 < η) (K : ℝ) :
    Tendsto (fun β : Sensitivity => K * (β : ℝ) * Real.exp (-((β : ℝ) * η))) atTop (𝓝 0) := by
  have hβ : Tendsto (fun β : Sensitivity => (β : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hβ.atTop_mul_const hη)
  have he : Tendsto (fun β : Sensitivity =>
      (K / η) * ((β : ℝ) * η * Real.exp (-((β : ℝ) * η)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, mul_zero] using ht.const_mul (K / η)
  apply he.congr
  intro β
  field_simp [hη.ne']

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {a : Selector T.support} {u : Valuation S} {r η C A : ℝ}

/-- One tail and rate control every conditional distribution, every pair of
closest-menu logits for the same focal class, and all scaled differences of
winners tied at the center. The tube width can be any fixed positive multiple
of the exponential. No fixed-point hypothesis is used. -/
theorem TiedBounds.tube_estimates (h : TiedBounds T u a r η C)
    (ha : IsStrictSelector T.support u a) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : Sensitivity in atTop, ∀ v ∈ Metric.closedBall u r,
      (∀ i ∈ WinningClasses a, |v i - u i| ≤ A * Real.exp (-((β : ℝ) * η))) →
      let d := K * (β : ℝ) * Real.exp (-((β : ℝ) * η))
      (∀ s : S, (∑ ω ∈ menusFor T.support s,
        |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤ d) ∧
      (∀ s : S, ∀ ω ∈ closestMenus T u s, ∀ ν ∈ closestMenus T u s,
        |logit β v ω.val s / logit β v ν.val s - 1| ≤ d) ∧
      (∀ i ∈ WinningClasses a, ∀ j ∈ WinningClasses a,
        u i = u j → |(β : ℝ) * (v i - v j)| ≤ d) := by
  let n : ℝ := Fintype.card S
  let D := n + 3 + 2 * A
  let c (s : S) := 2 / closestMass T u s
  let M := 4 + ‖c‖
  let K := M * D
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD : 0 < D := by unfold D; positivity
  have hM : 4 ≤ M := le_add_of_nonneg_right (norm_nonneg _)
  have hc (s : S) : c s ≤ M :=
    (le_abs_self _).trans ((norm_le_pi_norm c s).trans (le_add_of_nonneg_left (by norm_num)))
  have hK : 0 < K := mul_pos (lt_of_lt_of_le (by norm_num) hM) hD
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : Sensitivity),
    (tendsto_tube_rate h.rate_pos D).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num)] with β hβ hsmall
  intro v hv hw
  let E := Real.exp (-((β : ℝ) * η))
  let δ := D * (β : ℝ) * E
  let scale (s : S) := Real.exp ((β : ℝ) * (minimumMenuLoss T u s + u s - v s))
  have hβ' : (1 : ℝ) ≤ β := hβ
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hδ : 0 ≤ δ := mul_nonneg (mul_nonneg hD.le β.coe_nonneg) hE
  have hhalf : δ ≤ 1 / 2 := hsmall.le
  have hAδ : A * (β : ℝ) * E ≤ δ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show A ≤ D by unfold D; linarith) β.coe_nonneg) hE
  have hA₁ := hAδ.trans (hhalf.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hδK : M * δ = K * (β : ℝ) * E := by unfold δ K; ring
  have hbound (s : S) (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) :
      |scale s * logit β v ω.val s - (if ω ∈ closestMenus T u s then 1 else 0)| ≤ δ := by
    have hF := h.tube_factor_error ha β hA₁ v hv hw s ω hω
    by_cases hmin : ω ∈ closestMenus T u s
    · rw [ite_eq_left hmin]
      refine (hF.1 hmin).trans ?_
      calc
        _ ≤ n * (β : ℝ) * E + 2 * (A * β * E) := add_le_add
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hn hβ') hE) le_rfl
        _ = (n + 2 * A) * (β : ℝ) * E := by ring
        _ ≤ δ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show n + 2 * A ≤ D by unfold D; linarith)
            β.coe_nonneg) hE
    · obtain ⟨hpos, hu⟩ := hF.2 hmin
      rw [ite_eq_right hmin, sub_zero, abs_of_pos hpos]
      exact hu.trans (mul_le_mul_of_nonneg_right
        ((show 3 ≤ D by unfold D; linarith).trans (le_mul_of_one_le_right hD.le hβ')) hE)
  have hclosest (s : S) (ω : Menu T.support) (hω : ω ∈ closestMenus T u s) :
      |scale s * logit β v ω.val s - 1| ≤ δ := by
    simpa only [ite_eq_left hω] using hbound s ω (Finset.mem_filter.mp hω).1
  refine ⟨fun s => ?_, fun s ω hω ν hν => ?_, fun i hi j hj hij => ?_⟩
  · have hs : 0 < scale s := Real.exp_pos _
    exact (conditionalWeight_error_of_scale T β v u s hs hδ (hbound s)).trans
      ((mul_le_mul_of_nonneg_right (hc s) hδ).trans_eq hδK)
  · exact (ratio_error_of_scaled_bounds (Real.exp_pos _) hhalf
      (hclosest s ω hω) (hclosest s ν hν)).trans
        ((mul_le_mul_of_nonneg_right hM hδ).trans_eq hδK)
  · have hdiff : |v i - v j| ≤ A * E + A * E := by
      have h₁ := hw i hi
      rw [hij] at h₁
      have h₂ := hw j hj
      rw [abs_sub_comm] at h₂
      exact (abs_sub_le (v i) (u j) (v j)).trans (add_le_add h₁ h₂)
    rw [abs_mul, abs_of_nonneg β.coe_nonneg]
    calc
      _ ≤ (β : ℝ) * (A * E + A * E) := mul_le_mul_of_nonneg_left hdiff β.coe_nonneg
      _ = 2 * (A * (β : ℝ) * E) := by ring
      _ ≤ M * δ := (mul_le_mul_of_nonneg_left hAδ (by norm_num : (0 : ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ M) hδ)
      _ = _ := hδK

end CQL
