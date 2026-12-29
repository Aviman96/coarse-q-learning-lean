module

public import CQL.TransverseEscape.Stopped
public import CQL.TransverseEscape.Truncation

/-!
# Taylor's estimate for the stopped transverse process

December 24, Appendix A, lines 2612–2625. The local field bound and
factorization only require the starting point to be in the ball.
The global Taylor bound applies even when the endpoint leaves it.
-/

@[expose] public section
noncomputable section
namespace CQL.TransverseEscape
open MeasureTheory Filter Set
open scoped Topology

variable {Ω E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {F : E → E} {p : E} {Y : E → U} {A : E → U →L[ℝ] U}
    {d K r χ : ℝ} {W : ℕ → Ω → E} {V : ℕ → Ω → U} {n k : ℕ}

namespace Remainder

theorem taylor (h : Chart F p Y A d K r) {x y u z : E} {v : U} {a : ℝ}
    (ha : 0 ≤ a) (hx : dist x p < r) (hy : y = x + a • (F x + u))
    (hv : v = fderiv ℝ Y x z) :
    ‖Y y - euler a (A x) (Y x) - a • v‖ ≤
      2*K*a^2*(K^2 + ‖u‖^2) + a*K*‖u - z‖ := by
  obtain ⟨hf,_,he,_⟩ := h.local_data x hx
  have hk := h.bound
  have hd : y - x = a • (F x + u) := by rw [hy,add_sub_cancel_left]
  have hid : Y y - euler a (A x) (Y x) - a • v =
      (Y y - Y x - fderiv ℝ Y x (y-x)) + a • fderiv ℝ Y x (u-z) := by
    rw [euler_apply,hd,map_smul,map_add,he,hv,map_sub,smul_add,smul_sub]
    abel
  have h₁ : K * ‖y-x‖^2 ≤ 2*K*a^2*(K^2 + ‖u‖^2) := by
    rw [hd,norm_smul,Real.norm_of_nonneg ha,mul_pow]
    have hb := (norm_add_le (F x) u).trans (add_le_add_left hf ‖u‖)
    have hs : ‖F x + u‖^2 ≤ 2 * (K^2 + ‖u‖^2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      nlinarith only [sq_nonneg (K - ‖u‖)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg a)) hk.le).trans_eq
      (by ring)
  have h₂ : ‖a • fderiv ℝ Y x (u-z)‖ ≤ a*K*‖u-z‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ Y x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.smooth.first x) (norm_nonneg _))) ha
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add ((h.smooth.taylor hk.le x y).trans h₁) h₂)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem active_error {H : ℕ → Set Ω} {x : Ω} (hnk : n ≤ k) (hx : x ∈ alive H n k) :
    errorStep H n χ Y A W V k x = Y (W (k+1) x) -
      euler (gain χ k) (A (W k x)) (Y (W k x)) - gain χ k • V k x := by
  classical
  obtain ⟨h₁,h₂⟩ := stopped_date_step hnk hx
  simp only [errorStep,stoppedValue,h₁,h₂,stepMatrix,ite_eq_left hx,stoppedNoise,
    indicator_of_mem hx]

theorem known {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (h : Chart F p Y A d K r) (hw : ∀ i, StronglyMeasurable[ℱ i] (W i))
    (hv : StronglyMeasurable[ℱ (k+1)] (V k)) (hnk : n ≤ k) :
    StronglyMeasurable[ℱ (k+1)] (errorStep (inBall W p r) n χ Y A W V k) := by
  let H := inBall W p r
  let f := fun x => Y (W (k+1) x) -
      (Y (W k x) + gain χ k • A (W k x) (Y (W k x))) - gain χ k • V k x
  have he : errorStep H n χ Y A W V k = (alive H n k).indicator f := by
    funext x
    by_cases hx : x ∈ alive H n k
    · rw [active_error hnk hx,indicator_of_mem hx]
      rfl
    · rw [error_stopped hx,indicator_of_notMem hx]
  have hm := ℱ.mono (Nat.le_succ k)
  have hs : MeasurableSet[ℱ (k+1)] (alive H n k) :=
    hm _ (alive_known (ℱ := ℱ) (inBall_known hw) n k)
  have hy := h.smooth.diff.continuous
  have ha : Continuous (fun w => A w (Y w)) := h.continuous.clm_apply hy
  have hwk := (hw k).mono hm
  have hf : StronglyMeasurable[ℱ (k+1)] f :=
    ((hy.comp_stronglyMeasurable (hw (k+1))).sub
      ((hy.comp_stronglyMeasurable hwk).add
      ((ha.comp_stronglyMeasurable hwk).const_smul _))).sub (hv.const_smul _)
  rw [he]
  exact hf.indicator hs

theorem norm_bound (h : Chart F p Y A d K r) (hχ : 0 < χ) {u z : E} {x : Ω}
    (hw : W (k+1) x = W k x + gain χ k • (F (W k x) + u))
    (hv : V k x = fderiv ℝ Y (W k x) z) (hnk : n ≤ k) :
    ‖errorStep (inBall W p r) n χ Y A W V k x‖ ≤
      2*K*(gain χ k)^2*(K^2 + ‖u‖^2) + gain χ k*K*‖u-z‖ := by
  have ha := gain_pos hχ k
  by_cases hx : x ∈ alive (inBall W p r) n k
  · rw [active_error hnk hx]
    exact taylor h ha.le (alive_now hx hnk) hw hv
  · have hk := h.bound
    rw [error_stopped hx,norm_zero]
    positivity

end Remainder

end CQL.TransverseEscape
