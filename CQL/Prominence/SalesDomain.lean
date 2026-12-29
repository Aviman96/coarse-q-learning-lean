module

public import CQL.Prominence.PolicyFibers
public import Mathlib.Topology.Order.Lattice

/-! The closed sales domain and its two surplus faces in G.14, PDF pp. 125–126. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def surplus (M : Market J) (cut : ℝ) (d : Fin J → ℝ) : ℝ := ∑ i, (M.product i-cut)*d i

def feasibleSales (M : Market J) : Set (Fin J → ℝ) :=
  {d | (∀ i, d i ∈ Icc 0 1) ∧ 0 ≤ surplus M M.outside d ∧ surplus M M.competitor d ≤ 0}

def minSale (M : Market J) (d : Fin J → ℝ) : ℝ :=
  Finset.univ.inf' ⟨M.some_above_outside.choose,Finset.mem_univ _⟩ d

def faceFrequency (M : Market J) (d : Fin J → ℝ) : ℝ := (mean d-minSale M d)/(1-minSale M d)

def minimumFrequency (M : Market J) (d : Fin J → ℝ) : ℝ :=
  if surplus M M.competitor d < 0 then mean d else faceFrequency M d

def sequenceFrequencyLimits (M : Market J) (d : Fin J → ℝ) : Set ℝ :=
  {y | ∃ τ : ℕ → Rule J, Tendsto (limitSales M ∘ τ) atTop (𝓝 d) ∧ y = liminf (frequency ∘ τ) atTop}

@[fun_prop] theorem continuous_surplus (M : Market J) (c : ℝ) : Continuous (surplus M c) := by unfold surplus; fun_prop
@[fun_prop] theorem continuous_stateMean : Continuous (mean (J := J)) := by unfold mean; fun_prop
@[fun_prop] theorem continuous_minSale (M : Market J) : Continuous (minSale M) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

theorem feasibleSales_closed (M : Market J) : IsClosed (feasibleSales M) := by
  have he : feasibleSales M = (Icc (0 : Fin J → ℝ) 1) ∩
      ((surplus M M.outside) ⁻¹' Ici 0 ∩ (surplus M M.competitor) ⁻¹' Iic 0) := by
    ext d
    exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2⟩,
      fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [he]
  exact isClosed_Icc.inter ((isClosed_Ici.preimage (continuous_surplus _ _)).inter (isClosed_Iic.preimage (continuous_surplus _ _)))

theorem surplus_rule (M : Market J) (c : ℝ) (τ : Rule J) :
    surplus M c (ruleVector τ) = J * surplusMoment M c (ruleVector τ) := by
  change (∑ i, _) = (J : ℝ) * ((∑ i, _) / J)
  field_simp [M.card_pos.ne']

@[simp] theorem surplus_zero (M : Market J) (c : ℝ) : surplus M c 0 = 0 := by simp [surplus]

theorem surplus_one (M : Market J) (c : ℝ) : surplus M c 1 = J * (mean M.product-c) := by
  simp only [surplus,Pi.one_apply,mul_one,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mean]
  field_simp [M.card_pos.ne']

theorem surplus_add_const (M : Market J) (c a b : ℝ) (d : Fin J → ℝ) :
    surplus M c (fun i => a+b*d i) = a * surplus M c 1 + b * surplus M c d := by
  simp only [surplus,Finset.mul_sum,← Finset.sum_add_distrib,Pi.one_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem outside_surplus_eq (M : Market J) (d : Fin J → ℝ) :
    surplus M M.outside d = surplus M M.competitor d + (M.competitor-M.outside)*(∑ i, d i) := by
  simp only [surplus,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sale_sum_pos {d : Fin J → ℝ} (h : ∀ i, 0 ≤ d i) (hne : d ≠ 0) : 0 < ∑ i, d i := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h i) (fun he => hne ?_)
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp he.symm i (Finset.mem_univ i)

theorem minSale_le (M : Market J) (d : Fin J → ℝ) (i : Fin J) : minSale M d ≤ d i := Finset.inf'_le _ (Finset.mem_univ i)

theorem le_minSale (M : Market J) (d : Fin J → ℝ) {b : ℝ} (h : ∀ i, b ≤ d i) : b ≤ minSale M d :=
  Finset.le_inf' _ _ fun i _ => h i

@[simp] theorem minSale_zero (M : Market J) : minSale M 0 = 0 :=
  le_antisymm (minSale_le M _ M.some_above_outside.choose) (le_minSale M _ fun _ => le_rfl)

@[simp] theorem minimumFrequency_zero (M : Market J) : minimumFrequency M 0 = 0 := by simp [minimumFrequency,faceFrequency,mean]

theorem minSale_lt_one (M : Market J) {d : Fin J → ℝ} (hd : d ∈ feasibleSales M) : minSale M d < 1 := by
  by_contra! h
  have he : d = 1 := funext fun i => le_antisymm (hd.1 i).2 (h.trans (minSale_le M d i))
  have hn := hd.2.1
  rw [he,surplus_one] at hn
  exact (mul_neg_of_pos_of_neg M.card_pos (sub_neg.mpr M.mean_lt_outside)).not_ge hn

theorem mean_le_one_of_box (M : Market J) {d : Fin J → ℝ} (hd : ∀ i, d i ∈ Icc 0 1) : mean d ≤ 1 :=
  frequency_le_one M (fun i => ⟨d i,hd i⟩)

theorem faceFrequency_le_mean (M : Market J) {d : Fin J → ℝ} (h : d ∈ feasibleSales M) : faceFrequency M d ≤ mean d := by
  apply (div_le_iff₀ (sub_pos.mpr (minSale_lt_one M h))).2
  nlinarith [mul_nonneg (le_minSale M d fun i => (h.1 i).1) (sub_nonneg.mpr (mean_le_one_of_box M h.1))]

theorem mean_policy_mix (M : Market J) (τ : Rule J) (q : ℝ) :
    mean (fun i => q+(1-q)*(τ i : ℝ)) = q+(1-q)*frequency τ := by
  rw [mean_add,mean_const M]
  simp_rw [mul_comm (1-q)]
  rw [mean_mul_const]
  rfl

/-- Every actual representation with common competitive rate q and unit promoted
rate has frequency at least the competitor-face value. -/
theorem faceFrequency_le_policy (M : Market J) (τ : Rule J) {d : Fin J → ℝ} (h : d ∈ feasibleSales M)
    (q : ℝ) (hq : q ≤ 1) (he : ∀ i, d i = q+(1-q)*(τ i : ℝ)) : faceFrequency M d ≤ frequency τ := by
  have hmin : q ≤ minSale M d := le_minSale M d fun i => by rw [he i]; exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq) (τ i).2.1)
  have hm : mean d = q+(1-q)*frequency τ := (congrArg mean (funext he)).trans (mean_policy_mix M τ q)
  apply (div_le_iff₀ (sub_pos.mpr (minSale_lt_one M h))).2
  rw [hm]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr (frequency_le_one M τ))]

end CQL.Prominence
