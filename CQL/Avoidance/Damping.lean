module

public import CQL.Avoidance.Factors
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Choosing the smaller discount and a common Euler step

An eigenvalue with positive real part allows a smaller positive
discount, strictly off the real parts of every characteristic root.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter
open scoped Topology

theorem discount_gap (r : Multiset ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ c ∈ Ioo 0 t, ∀ z ∈ r, z.re + -c ≠ 0 := by
  classical
  obtain ⟨c,hc,he⟩ := (Set.Ioo_infinite ht).exists_notMem_finite
    ((r.toFinset.finite_toSet).image Complex.re)
  refine ⟨c,hc,fun z hz h => he ⟨z,Multiset.mem_toFinset.mpr hz,?_⟩⟩
  linarith

theorem acceptable_near (r : Multiset ℂ) (α : ℝ) : ∀ᶠ a : ℝ in 𝓝 0, Accept r α a := by
  classical
  have he : ∀ᶠ a : ℝ in 𝓝 0, ∀ z : ↥r.toFinset, Damped ((z : ℂ) + (α : ℂ)) a :=
    eventually_all.mpr fun _ => damped_near _
  exact he.mono fun _ h z hz => h ⟨z,Multiset.mem_toFinset.mpr hz⟩

def rescaled (a : ℕ → ℝ) (c : ℝ) (k : ℕ) := a k / (1 + c * a k)

theorem rescaled_pos {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) :
    0 < rescaled a c k := div_pos (ha k) (add_pos one_pos (mul_pos hc (ha k)))

theorem acceptable_small (r : Multiset ℂ) (c : ℝ) :
    ∃ δ > 0, ∀ a : ℕ → ℝ, (∀ k, 0 < a k) → (∀ k, a k < δ) →
      ∀ k, Accept r (-c) (rescaled a c k) := by
  have hf : ContinuousAt (fun x : ℝ => x / (1 + c*x)) 0 :=
    continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by simp)
  have ht : Tendsto (fun x : ℝ => x / (1 + c*x)) (𝓝 0) (𝓝 0) := by
    simpa using hf.tendsto
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (acceptable_near r (-c)))
  refine ⟨δ,hδ,fun a ha hb k => hh ?_⟩
  rw [dist_zero_right,Real.norm_of_nonneg (ha k).le]
  exact hb k

def discount (a : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => discount a c k / (1 + c * a k)

variable {a : ℕ → ℝ} {c : ℝ}

theorem discount_pos (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) :
    0 < discount a c k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact div_pos ih (add_pos one_pos (mul_pos hc (ha k)))

theorem discount_step (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) :
    discount a c (k+1) * (1 + c * a k) = discount a c k := by
  rw [discount,div_mul_cancel₀ _ (add_pos one_pos (mul_pos hc (ha k))).ne']

theorem discount_estimate (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) :
    discount a c k * (1 + c * ∑ j ∈ Finset.range k, a j) ≤ 1 := by
  induction k with
  | zero => simp [discount]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hn := Finset.sum_nonneg (s := Finset.range k) (fun j _ => (ha j).le)
    refine le_trans ?_ ih
    rw [← discount_step hc ha k]
    have he := mul_nonneg (mul_nonneg hc.le (ha k).le) (mul_nonneg hc.le hn)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) (discount_pos hc ha _).le

theorem discount_le (hc : 0 < c) (ha : ∀ k, 0 < a k) (k : ℕ) : discount a c k ≤ 1 :=
  le_trans (le_mul_of_one_le_right (discount_pos hc ha k).le (le_add_of_nonneg_right
    (mul_nonneg hc.le (Finset.sum_nonneg (s := Finset.range k) (fun j _ => (ha j).le)))))
    (discount_estimate hc ha k)

theorem discount_tendsto (hc : 0 < c) (ha : ∀ k, 0 < a k)
    (ht : Tendsto (fun k => ∑ j ∈ Finset.range k, a j) atTop atTop) :
    Tendsto (discount a c) atTop (𝓝 0) := by
  have hu := tendsto_atTop_add_const_left _ 1 (ht.const_mul_atTop hc)
  apply squeeze_zero (fun k => (discount_pos hc ha k).le) _
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hu)
  intro k
  exact (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hc.le (Finset.sum_nonneg fun j _ => (ha j).le)))).mpr (discount_estimate hc ha k)

end CQL.Avoidance
