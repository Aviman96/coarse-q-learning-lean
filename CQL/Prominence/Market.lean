module

public import CQL.Core.Equilibrium
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite market and a fixed stationary prominence rule

Appendix G, (G.1)–(G.6), lines 4327–4488, PDF pp. 104–106.
The state distribution is uniform. At finite sensitivity only the supported
menus contribute to sales and conditional rewards.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace CQL.Prominence

variable {J : ℕ}

def mean (f : Fin J → ℝ) : ℝ := (∑ i, f i) / J

structure Market (J : ℕ) where
  product : Fin J → ℝ
  margin : Fin J → ℝ
  outside : ℝ
  competitor : ℝ
  mean_lt_outside : mean product < outside
  outside_lt_competitor : outside < competitor
  some_above_outside : ∃ i, outside < product i
  margin_nonneg : ∀ i, 0 ≤ margin i

abbrev Rule (J : ℕ) := Fin J → Set.Icc (0 : ℝ) 1

def frequency (τ : Rule J) : ℝ := mean fun i => (τ i : ℝ)
def promotedMass (M : Market J) (τ : Rule J) : ℝ :=
  mean fun i => (τ i : ℝ) * M.product i

-- The two conditional means have economic content on their positive-mass rows.
def promotedMean (M : Market J) (τ : Rule J) : ℝ := promotedMass M τ / frequency τ
def competitiveMean (M : Market J) (τ : Rule J) : ℝ :=
  (mean M.product - promotedMass M τ) / (1 - frequency τ)

def expValue (β : Sensitivity) (v : ℝ) : ℝ := Real.exp ((β : ℝ) * v)
def promotedRate (M : Market J) (β : Sensitivity) (v : ℝ) : ℝ :=
  expValue β v / (expValue β v + expValue β M.outside)
def fullDenom (M : Market J) (β : Sensitivity) (v : ℝ) : ℝ :=
  expValue β v + expValue β M.outside + expValue β M.competitor
def competitiveRate (M : Market J) (β : Sensitivity) (v : ℝ) : ℝ :=
  expValue β v / fullDenom M β v
def ratio (M : Market J) (β : Sensitivity) (v : ℝ) : ℝ :=
  competitiveRate M β v / promotedRate M β v

def scalarDenom (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : ℝ :=
  expValue β v + expValue β M.outside + frequency τ * expValue β M.competitor

-- The moment numerator U − T μ̄ extends G.4 continuously to both endpoint rules.
def target (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : ℝ :=
  mean M.product + (promotedMass M τ - frequency τ * mean M.product) *
    expValue β M.competitor / scalarDenom M τ β v

def residual (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : ℝ :=
  (v - mean M.product) * (expValue β v + expValue β M.outside) +
    (frequency τ * v - promotedMass M τ) * expValue β M.competitor

def sales (τ : Rule J) (A B : ℝ) (i : Fin J) : ℝ :=
  (τ i : ℝ) * A + (1 - (τ i : ℝ)) * B

def competitorShare (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : ℝ :=
  (1 - frequency τ) * (expValue β M.competitor / fullDenom M β v)
def outsideShare (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : ℝ :=
  frequency τ * (1 - promotedRate M β v) +
    (1 - frequency τ) * (expValue β M.outside / fullDenom M β v)

def profit (M : Market J) (d : Fin J → ℝ) : ℝ := mean fun i => M.margin i * d i
def welfare (M : Market J) (d : Fin J → ℝ) (c o : ℝ) : ℝ :=
  (mean fun i => M.product i * d i) + M.competitor * c + M.outside * o

def finiteSales (M : Market J) (τ : Rule J) (β : Sensitivity) (v : ℝ) : Fin J → ℝ :=
  sales τ (promotedRate M β v) (competitiveRate M β v)


theorem Market.card_pos (M : Market J) : 0 < (J : ℝ) := by
  obtain ⟨i, _⟩ := M.some_above_outside
  exact_mod_cast i.pos

theorem mean_add (f g : Fin J → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_sub (f g : Fin J → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_mul_const (f : Fin J → ℝ) (c : ℝ) :
    mean (fun i => f i * c) = mean f * c := by
  simp only [mean, ← Finset.sum_mul]
  ring

theorem mean_const (M : Market J) (c : ℝ) : mean (fun _ : Fin J => c) = c := by
  simp [mean, M.card_pos.ne']

theorem mean_eq_zero_iff_of_nonneg (M : Market J) (f : Fin J → ℝ) (hf : ∀ i, 0 ≤ f i) :
    mean f = 0 ↔ ∀ i, f i = 0 := by
  simp [mean, M.card_pos.ne', Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)]

theorem frequency_nonneg (τ : Rule J) : 0 ≤ frequency τ :=
  div_nonneg (Finset.sum_nonneg fun i _ => (τ i).property.1) (Nat.cast_nonneg _)

theorem mean_complement (M : Market J) (τ : Rule J) :
    mean (fun i => 1 - (τ i : ℝ)) = 1 - frequency τ := by
  rw [mean_sub, mean_const M]
  rfl

theorem frequency_le_one (M : Market J) (τ : Rule J) : frequency τ ≤ 1 := by
  have h : 0 ≤ mean (fun i => 1 - (τ i : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (τ i).property.2) (Nat.cast_nonneg _)
  linarith [mean_complement M τ]

theorem frequency_eq_zero_iff (M : Market J) (τ : Rule J) :
    frequency τ = 0 ↔ ∀ i, (τ i : ℝ) = 0 :=
  mean_eq_zero_iff_of_nonneg M _ (fun i => (τ i).property.1)

theorem frequency_eq_one_iff (M : Market J) (τ : Rule J) :
    frequency τ = 1 ↔ ∀ i, (τ i : ℝ) = 1 := by
  have h := mean_eq_zero_iff_of_nonneg M _ (fun i => sub_nonneg.mpr (τ i).property.2)
  rw [mean_complement M τ] at h
  simpa only [sub_eq_zero, eq_comm (a := (1 : ℝ))] using h

theorem promotedMass_of_frequency_zero (M : Market J) (τ : Rule J) (h : frequency τ = 0) :
    promotedMass M τ = 0 := by simp [promotedMass, mean, (frequency_eq_zero_iff M τ).mp h]

theorem promotedMass_of_frequency_one (M : Market J) (τ : Rule J) (h : frequency τ = 1) :
    promotedMass M τ = mean M.product := by simp [promotedMass, (frequency_eq_one_iff M τ).mp h]

theorem promoted_moment (M : Market J) (τ : Rule J) (h : 0 < frequency τ) :
    frequency τ * promotedMean M τ = promotedMass M τ := by
  unfold promotedMean
  field_simp

theorem competitive_moment (M : Market J) (τ : Rule J) (h : frequency τ < 1) :
    (1 - frequency τ) * competitiveMean M τ = mean M.product - promotedMass M τ := by
  unfold competitiveMean
  field_simp [ne_of_gt (sub_pos.mpr h)]

theorem mean_product_complement (M : Market J) (τ : Rule J) :
    mean (fun i => (1 - (τ i : ℝ)) * M.product i) = mean M.product - promotedMass M τ := by
  simp_rw [sub_mul, one_mul]
  exact mean_sub _ _

theorem competitiveMean_eq_sum (M : Market J) (τ : Rule J) :
    competitiveMean M τ =
      (∑ i, (1 - (τ i : ℝ)) * M.product i) / ((J : ℝ) * (1 - frequency τ)) := by
  rw [competitiveMean, ← mean_product_complement, mean, div_div]

theorem mean_sales (M : Market J) (τ : Rule J) (A B : ℝ) :
    mean (sales τ A B) = frequency τ * A + (1 - frequency τ) * B := by
  unfold sales
  rw [mean_add, mean_mul_const, mean_mul_const, mean_complement M]
  rfl

theorem mean_product_sales (M : Market J) (τ : Rule J) (A B : ℝ) :
    mean (fun i => M.product i * sales τ A B i) =
      promotedMass M τ * A + (mean M.product - promotedMass M τ) * B := by
  have h i : M.product i * sales τ A B i =
      ((τ i : ℝ) * M.product i) * A + ((1 - (τ i : ℝ)) * M.product i) * B := by
    unfold sales
    ring
  simp_rw [h]
  rw [mean_add, mean_mul_const, mean_mul_const, mean_product_complement]
  rfl

end CQL.Prominence
