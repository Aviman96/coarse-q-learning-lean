module

public import CQL.Bayesian.Prior
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Concentration and posterior moments at all targets

Use strict coordinate distances for the product sup ball. The same
bounds allow deterministic coordinates and singleton alphabets.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Filter Set Topology

variable {S Y : Type*} [Fintype Y]

def near (z : S → Law Y) (δ : ℝ) : Set (S → Y → ℝ) :=
  {q | ∀ i j, |q i j - (z i).mass j| < δ}

variable [Fintype S] {z : S → Law Y} {δ : ℝ} {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)}

theorem measurable_near (z : S → Law Y) (δ : ℝ) : MeasurableSet (near z δ) := by
  simp only [near,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have h : Measurable (fun q : S → Y → ℝ => q i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hm : Measurable (fun q : S → Y → ℝ => q i j - (z i).mass j) := h.sub measurable_const
  simpa only [Real.norm_eq_abs] using measurableSet_lt hm.norm (measurable_const (a := δ))

def concentrated (P : Measure (S → Y → ℝ)) (z : S → Law Y) (δ : ℝ) : Prop :=
  1 - δ < P.real (near z δ)

def sumSquares (z : S → Law Y) (q : S → Y → ℝ) := ∑ i, ∑ j, (q i j - (z i).mass j)^2

theorem outside_le (z : S → Law Y) (hδ : 0 < δ) (q : S → Y → ℝ) :
    (near z δ)ᶜ.indicator (fun _ => δ^2) q ≤ sumSquares z q := by
  by_cases h : q ∈ near z δ
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [indicator_of_mem (mem_compl h)]
  simp only [near, mem_ofPred_eq, not_forall, not_lt] at h
  obtain ⟨i,j,hij⟩ := h
  have he : δ^2 ≤ (q i j - (z i).mass j)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hij 2
  refine he.trans (le_trans ?_ (Finset.single_le_sum
    (f := fun k => ∑ y, (q k y - (z k).mass y)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  exact Finset.single_le_sum (f := fun y => (q i y - (z i).mass y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

variable [DecidableEq S] [DecidableEq Y]

theorem ProductPrior.risk_bound (h : ProductPrior a P) (ha : PositiveShapes a)
    (z : S → Law Y) (hδ : 0 < δ) :
    (1 - P.real (near z δ)) * δ^2 ≤ totalRisk a z := by
  let _ := h.probability ha
  have hs := measurable_near z δ
  have hi (i : S) (j : Y) := h.error_integrable ha i j ((z i).mass j)
  have hj (i : S) : Integrable (fun q => ∑ j, (q i j - (z i).mass j)^2) P :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have hk : Integrable (sumSquares z) P := integrable_finsetSum _ (fun i _ => hj i)
  have hb := integral_mono_ae ((integrable_const (δ^2)).indicator hs.compl) hk
    (Eventually.of_forall (outside_le z hδ))
  rw [integral_indicator_const _ hs.compl,smul_eq_mul,probReal_compl_eq_one_sub hs] at hb
  refine hb.trans_eq ?_
  unfold sumSquares totalRisk
  rw [integral_finsetSum _ (fun i _ => hj i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => h.error_identity ha i j _

theorem approximating_concentration (z : S → Law Y) {b : Y → ℝ} (hb : ∀ j, 0 < b j)
    (hδ : 0 < δ) :
    ∀ᶠ L in atTop, PositiveShapes (approximatingShapes z b L) ∧
      ∀ P, ProductPrior (approximatingShapes z b L) P → concentrated P z δ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (totalRisk_tendsto z b).eventually (gt_mem_nhds (mul_pos hδ (sq_pos_of_pos hδ)))]
    with L hL h
  have ha := approximating_pos z hb hL
  refine ⟨ha,fun P hp => ?_⟩
  have ht := lt_of_le_of_lt (hp.risk_bound ha z hδ) h
  have he := lt_of_mul_lt_mul_right ht (sq_nonneg δ)
  unfold concentrated
  linarith

theorem concentrated_exists [Nonempty Y] (z : S → Law Y) (hδ : 0 < δ) :
    ∃ a P, PositiveShapes a ∧ ProductPrior a P ∧ concentrated P z δ := by
  obtain ⟨L,hL,h⟩ := (approximating_concentration z (b := fun _ => 1) (fun _ => one_pos) hδ).exists
  obtain ⟨P,hP⟩ := ProductPrior.exists_prior (approximatingShapes z (fun _ => 1) L)
  exact ⟨_,P,hL,hP,h P hP⟩

theorem ProductPrior.risk_small (h : ProductPrior a P) (ha : PositiveShapes a)
    (_hδ : 0 < δ) (hn : concentrated P z δ) (i : S) (j : Y) :
    risk a z i j < δ^2 + δ := by
  let _ := h.probability ha
  have hs := measurable_near z δ
  have hc := (integrable_const (μ := P) (1 : ℝ)).indicator hs.compl
  have hi : Integrable (fun q => δ^2 + (near z δ)ᶜ.indicator (fun _ => (1 : ℝ)) q) P :=
    (integrable_const _).add hc
  have he := h.error_integrable ha i j ((z i).mass j)
  have hu : ∀ᵐ q ∂P, (q i j - (z i).mass j)^2 ≤
      δ^2 + (near z δ)ᶜ.indicator (fun _ => (1 : ℝ)) q := by
    filter_upwards [h.interior ha] with q hq
    by_cases hq' : q ∈ near z δ
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq'),add_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hq' i j).le 2
    rw [indicator_of_mem (mem_compl hq')]
    have h₀ := (hq i).positive j
    have h₁ := (hq i).le_one j
    have h₂ := (z i).nonneg j
    have h₃ := (z i).le_one j
    have hq1 : |q i j - (z i).mass j| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := pow_le_pow_left₀ (abs_nonneg _) hq1 2
    rw [sq_abs,one_pow] at ht
    exact ht.trans (le_add_of_nonneg_left (sq_nonneg δ))
  have hb := integral_mono_ae he hi hu
  rw [h.error_identity ha,integral_add (integrable_const _) hc,integral_const,
    probReal_univ,one_smul,integral_indicator_const _ hs.compl,
    probReal_compl_eq_one_sub hs,smul_eq_mul,mul_one] at hb
  unfold concentrated at hn
  refine lt_of_le_of_lt hb ?_
  linarith

end CQL.Bayesian
