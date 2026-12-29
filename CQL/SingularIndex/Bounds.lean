module

public import CQL.WitnessTree.Application
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The rescaled residual and quadratic agree in sign in a leading coordinate -/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree WitnessJets SparseBox Filter Real
open scoped Topology

def values (z : Triple) : Triple :=
  (T z.1 z.2.1 z.2.2, X z.1 z.2.1, X z.1 z.2.2)

theorem rows_center (z : Triple) (i : Fin 3) :
    row center (embed center z) i = coord (values z) i := by
  fin_cases i
  · exact top_center z.1 z.2.1 z.2.2
  · exact (sparse center z.1 z.2.1 z.2.2).1.trans (left_center ..)
  · exact (sparse center z.1 z.2.1 z.2.2).2.trans (right_center ..)

theorem small_error {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z : Triple in 𝓝 0, ‖values z - quadratic k z‖ ≤ c * ‖z‖^2 := by
  have hx : Tendsto (fun z : Triple => (z.1,z.2.1)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hy : Tendsto (fun z : Triple => (z.1,z.2.2)) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_snd.snd).continuousAt
  filter_upwards [T_isLittleO.bound hc,hx.eventually (X_isLittleO.bound hc),
    hy.eventually (X_isLittleO.bound hc)] with z ht hl hr
  have h₁ : ‖(z.1,z.2.1)‖ ≤ ‖z‖ :=
    max_le (norm_fst_le z) ((norm_fst_le z.2).trans (norm_snd_le z))
  have h₂ : ‖(z.1,z.2.2)‖ ≤ ‖z‖ :=
    max_le (norm_fst_le z) ((norm_snd_le z.2).trans (norm_snd_le z))
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at ht hl hr
  change max _ (max _ _) ≤ _
  exact max_le ht (max_le
    (hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hc.le))
    (hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hc.le)))

theorem leading :
    ∀ᶠ z : Triple in 𝓝 0, z ≠ 0 →
      ∃ i : Fin 3, |coord (values z) i - coord (quadratic k z) i| <
        |coord (quadratic k z) i| := by
  obtain ⟨c,hc,hl⟩ := quadratic_lower k_neg
  filter_upwards [small_error (half_pos hc)] with z he hn
  have ht := he.trans_lt ((mul_lt_mul_of_pos_right (half_lt_self hc)
    (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le (hl z))
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  apply ht.not_ge
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  exact max_le_max h₀ (max_le_max h₁ h₂)

theorem separated {a b d t : ℝ} (hd : 0 < d) (he : |d*a-b| < |b|)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : a + t*(b-a) ≠ 0 := by
  have same {u v : ℝ} (hu : 0 < v) (hv : |d*u-v| < |v|) : 0 < u + t*(v-u) := by
    rw [abs_of_pos hu] at hv
    have hau : 0 < d*u := by linarith [(abs_lt.mp hv).1]
    have hp := pos_of_mul_pos_right hau hd.le
    rcases ht.1.eq_or_lt with h|h
    · simpa [← h] using hp
    · nlinarith [mul_pos h hu,mul_nonneg (sub_nonneg.mpr ht.2) hp.le]
  rcases lt_trichotomy 0 b with h|h|h
  · exact (same h he).ne'
  · subst b
    rw [abs_zero] at he
    exact (he.not_ge (abs_nonneg _)).elim
  · have hh : |d*(-a)-(-b)| < |-b| := by
      rw [mul_neg,neg_sub_neg,abs_sub_comm,abs_neg]
      exact he
    linarith [same (neg_pos.mpr h) hh]

end CQL.SingularIndex
