module

public import CQL.Avoidance.Control

/-!
# Diameter of the projected martingale sums on two nearby histories
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {c : ℝ} {A : Module.End ℝ E} {η ρ : ℝ}
    {x u : ℕ → E} {T : ℕ} {z : ℂ} {L : Obs E}

theorem telescope_error (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k)
    (hL : ∀ v, L (A v) = z * L v) (hη : 0 ≤ η) (h : Comparison A a T η ρ x u)
    {K : ℝ} (hK : 0 ≤ K) (hm : ∀ k ≤ T, discount a c k * ‖x k‖ ≤ K * ρ) :
    ‖inverseEuler a z T * L (x T) - L (x 0) - observedSum a z L u T‖ ≤
      (‖L‖ * η * (K * ρ)) * (1 / (z.re - c)) := by
  let v (k : ℕ) := inverseEuler a z k * L (x k)
  have he : inverseEuler a z T * L (x T) - L (x 0) - observedSum a z L u T =
      ∑ k ∈ Finset.range T, (v (k+1) - v k - observed a z L u k) := by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub v]
    simp [v,observedSum,inverseEuler]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun k hk => observe_error hc hz ha hL hη h hm k (Finset.mem_range.mp hk))).trans ?_)
  rw [← Finset.mul_sum]
  have hr := (norm_nonneg _).trans h.start
  exact mul_le_mul_of_nonneg_left (cost_sum hc hz ha T) (by positivity)

theorem comparison_diameter (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k)
    (hL : ∀ v, L (A v) = z * L v) (hη : 0 ≤ η) (h : Comparison A a T η ρ x u)
    {K : ℝ} (hK : 0 ≤ K) (hm : ∀ k ≤ T, discount a c k * ‖x k‖ ≤ K * ρ) :
    ‖observedSum a z L u T‖ ≤ ‖L‖ * (discount a c T * ‖x T‖ + ‖x 0‖) +
      (‖L‖ * η * (K * ρ)) * (1 / (z.re - c)) := by
  let y := inverseEuler a z T * L (x T) - L (x 0)
  have he : ‖y‖ ≤ ‖L‖ * (discount a c T * ‖x T‖ + ‖x 0‖) := by
    rw [mul_add,mul_left_comm]
    unfold y
    refine (norm_sub_le _ _).trans (add_le_add ?_ (L.le_opNorm _))
    rw [norm_mul]
    exact mul_le_mul (inverse_le hc hz ha T) (L.le_opNorm _) (norm_nonneg _)
      (discount_pos hc ha T).le
  have ht := telescope_error hc hz ha hL hη h hK hm
  calc
    _ = ‖y - (y - observedSum a z L u T)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add he ht)

variable [FiniteDimensional ℝ E]

/-- At fixed noise tolerance choose a sufficiently small neighborhood, a late
start and a sufficiently close starting cell to obtain *any* prescribed error.
The terminal displacement needs to be small only after discounting. -/
theorem noise_diameter (A : Module.End ℝ E)
    (hp : 0 < z.re) (hL : ∀ v, L (A v) = z * L v)
    {M ε : ℝ} (hm : 0 < M) (he : 0 < ε) :
    ∃ c > 0, c < z.re ∧ ∃ η > 0, ∃ δ > 0, ∃ θ > 0, θ ≤ M ∧
      ∀ {a : ℕ → ℝ} {T : ℕ} {t : ℝ} {x u : ℕ → E},
        0 ≤ t → (∀ k, 0 < a k) → (∀ k, a k < δ) →
        Comparison A a T η (M*t) x u →
        ‖x 0‖ ≤ θ*t → discount a c T * ‖x T‖ ≤ θ*t →
        ‖observedSum a z L u T‖ ≤ ε*t := by
  obtain ⟨c,⟨hc,hz'⟩,hg⟩ := discount_gap (A.charpoly.aroots ℂ) hp
  obtain ⟨B,hB,δ,hδ,K,hK,hb⟩ := comparison_estimate A hc hg
  have ht := sub_pos.mpr hz'
  let W := (‖L‖ * (K*M)) * (1 / (z.re - c))
  have hw : 0 ≤ W := by unfold W; positivity
  let η := min ((1/2)/B) ((ε/2)/(W+1))
  let θ := min M ((ε/2)/(2*‖L‖+1))
  have hη : 0 < η := by unfold η; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hl : θ ≤ M := min_le_left _ _
  have hs : B * η ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_left _ _)
  have hu : W * η ≤ ε/2 := by
    have hu' : η * (W+1) ≤ ε/2 :=
      (le_div_iff₀ (by positivity : 0 < W+1)).mp (min_le_right _ _)
    linarith
  have hv : 2*‖L‖*θ ≤ ε/2 := by
    have hv' : θ * (2*‖L‖+1) ≤ ε/2 :=
      (le_div_iff₀ (by positivity : 0 < 2*‖L‖+1)).mp (min_le_right _ _)
    linarith
  refine ⟨c,hc,hz',η,hη,δ,hδ,θ,hθ,hl,?_⟩
  intro a T t x u h₀ ha hs' h hi hf
  have hm' := hb ha hs' hη.le hs h (hf.trans (mul_le_mul_of_nonneg_right hl h₀))
  refine (comparison_diameter hc hz' ha hL hη.le h hK.le hm').trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hu h₀
  unfold W at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hv h₀,
    mul_le_mul_of_nonneg_left (add_le_add hf hi) (norm_nonneg L)]

end CQL.Avoidance
