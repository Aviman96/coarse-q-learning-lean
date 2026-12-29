module

public import CQL.Bayesian.Concentration
public import CQL.Bayesian.RewardUpdate
import Mathlib.Tactic.Linarith

/-!
# Consequences of the prior probability test

A coordinate strictly between zero and one forces the corresponding
total shape to be large. For a point mass no such claim is made.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open MeasureTheory Filter Set Topology

variable {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]
    {a : S → Y → ℝ} {P : Measure (S → Y → ℝ)} {δ : ℝ} {z : S → Law Y}

theorem small_test {b : ℝ} (hb : 0 < b) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ^2 + δ < b := by
  have ht : Tendsto (fun δ : ℝ => δ^2 + δ) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hid.pow 2).add hid
  exact ht.eventually (gt_mem_nhds hb)

theorem ProductPrior.predictive_near (h : ProductPrior a P) (ha : PositiveShapes a)
    (hδ : 0 < δ) (hn : concentrated P z δ) {ε : ℝ} (hε : 0 < ε)
    (hb : δ^2 + δ < ε^2) (i : S) (j : Y) :
    |predictive a i j - (z i).mass j| < ε := by
  let _ : Nonempty Y := ⟨j⟩
  have ht := (h.risk_small ha hδ hn i j).trans hb
  have hv := div_nonneg (mul_nonneg (ha.predictive i j).le
    (sub_nonneg.mpr (predictive_le_one ha i j))) (add_pos (ha.mass i) one_pos).le
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_right hv) ht) hε.le

def diffuse (q : Law Y) : Prop := ∃ j, 0 < q.mass j ∧ q.mass j < 1

omit [DecidableEq Y] in
theorem Law.deterministic {q : Law Y} (h : ¬diffuse q) :
    ∃ j, q.mass j = 1 ∧ ∀ k, 0 < q.mass k → k = j := by
  obtain ⟨j,hj⟩ := q.exists_pos
  have he : q.mass j = 1 := le_antisymm (q.le_one j)
    (le_of_not_gt (fun hl => h ⟨j,hj,hl⟩))
  refine ⟨j,he,fun k hk => ?_⟩
  by_contra hn
  classical
  have ht : ∑ i ∈ ({k,j} : Finset Y), q.mass i ≤ ∑ i, q.mass i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => q.nonneg i)
  rw [Finset.sum_pair hn,he,q.total] at ht
  linarith

theorem diffuse_mass (z : S → Law Y) {K : ℝ} (hK : 0 < K) (i : S) (hi : diffuse (z i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a P, PositiveShapes a → ProductPrior a P →
      concentrated P z δ → K < shapeMass a i := by
  obtain ⟨j,hj,hj'⟩ := hi
  let _ : Nonempty Y := ⟨j⟩
  let p := (z i).mass j
  have h₀ : 0 < p/2 := half_pos hj
  have h₁ : 0 < (1-p)/2 := half_pos (sub_pos.mpr hj')
  have hm := div_pos (mul_pos h₀ h₁) (add_pos hK one_pos)
  filter_upwards [self_mem_nhdsWithin,small_test (sq_pos_of_pos h₀),
    small_test (sq_pos_of_pos h₁),small_test hm] with δ hδ hl hr hs
  intro a P ha h hn
  have hl' : p/2 ≤ predictive a i j := by
    have hu := (abs_lt.mp (h.predictive_near ha hδ hn h₀ hl i j)).1
    change -(p/2) < predictive a i j - p at hu
    linarith
  have hr' : (1-p)/2 ≤ 1 - predictive a i j := by
    have hu := (abs_lt.mp (h.predictive_near ha hδ hn h₁ hr i j)).2
    change predictive a i j - p < (1-p)/2 at hu
    linarith
  by_contra! hle
  have hb : p/2 * ((1-p)/2) / (K+1) ≤ risk a z i j := by
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    have he := mul_le_mul hl' hr' h₁.le (ha.predictive i j).le
    exact div_le_div₀ ((mul_nonneg h₀.le h₁.le).trans he) he
      (add_pos (ha.mass i) one_pos) (add_le_add_left hle 1)
  exact (h.risk_small ha hδ hn i j).not_ge (hs.le.trans hb)

theorem prior_control (z : S → Law Y) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a P, PositiveShapes a → ProductPrior a P →
      concentrated P z δ → ∀ i, (∀ j, |predictive a i j - (z i).mass j| < ε) ∧
        (diffuse (z i) → K < shapeMass a i) := by
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, diffuse (z i) → ∀ a P, PositiveShapes a →
      ProductPrior a P → concentrated P z δ → K < shapeMass a i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : diffuse (z i)
    · exact (diffuse_mass z hK i hi).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [self_mem_nhdsWithin,small_test (sq_pos_of_pos hε),ht] with δ hδ hs hu
  exact fun a P ha h hn i => ⟨h.predictive_near ha hδ hn hε hs i,fun hi => hu i hi a P ha h hn⟩

end CQL.Bayesian
