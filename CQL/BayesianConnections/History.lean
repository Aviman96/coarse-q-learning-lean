module

public import CQL.NormalLearning.Bayes
public import CQL.Bayesian.Plan

/-!
# Posterior means on the observed path

December §5.1, lines 1742–1769, §6, line 1859, and Appendix H,
lines 9100–9128. The first model permits all real observations. The
second uses an arbitrary nonempty finite alphabet. Neither calculation
requires singleton menus or any distributional assumption on the data.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace CQL.BayesianConnections
open Bayesian NormalLearning

variable {S Y : Type*} [Fintype S] [DecidableEq S]
  (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S)

/-- The posterior formed from the product normal prior, including its
normalizing constant, posterior mean and one-step recursion. -/
theorem gaussian (w : Noise S) (r : ℕ → ℝ) (k : ℕ) :
    let π := priorLaw w κ v₀
    let L := NormalLearning.likelihood w c r k
    let m := estimate w κ v₀ c r
    Integrable L π ∧ 0 < (∫ u, L u ∂π) ∧
      π.withDensity (fun u => ENNReal.ofReal (L u / (∫ z, L z ∂π))) =
        posterior w κ v₀ c r k ∧
      m k = learningValuation κ v₀ c r k ∧
      ∀ s, m (k+1) s = m k s + visitIndicator c k s * gain κ c k s * (r k - m k s) := by
  obtain ⟨hi,hp,he⟩ := bayes_from_prior w κ v₀ c r k
  exact ⟨hi,hp,he,estimate_eq w κ v₀ c r k,NormalLearning.update w κ v₀ c r k⟩

/-- Only realized choices and reward labels strictly before the date. -/
def observations (c : ℕ → S) (y : ℕ → Y) (k : ℕ) :=
  (List.range k).map (fun j => (c j,y j))

omit [Fintype S] in
theorem observed_totals (r : Y → ℝ) (y : ℕ → Y) (k : ℕ) (s : S) :
    (visits s (observations c y k) : ℝ) = visitsBefore c k s ∧
    earnings r s (observations c y k) = ∑ j ∈ Finset.range k, visitIndicator c j s * r (y j) := by
  induction k with
  | zero => simp [observations,visits,earnings]
  | succ k ih =>
    have h : observations c y (k+1) = observations c y k ++ [(c k,y k)] := by
      simp only [observations,List.range_succ,List.map_append,List.map_singleton]
    have ht := stats_append r s (observations c y k) (c k,y k)
    rw [h,ht.1,ht.2,Nat.cast_add,ih.1,ih.2,visitsBefore_succ,Finset.sum_range_succ]
    by_cases he : c k = s <;> simp [visitIndicator,he]

variable [Fintype Y] [DecidableEq Y] [Nonempty Y]
  (r : Y → ℝ) {a : S → Y → ℝ} (ha : PositiveShapes a)
  (hm : ∀ s, shapeMass a s = κ.val s ∧ prediction r a s = v₀ s)

include ha hm in
omit [Fintype S] in
theorem finite_mean (y : ℕ → Y) (k : ℕ) :
    prediction r (post a (observations c y k)) =
      learningValuation κ v₀ c (r ∘ y) k := by
  funext s
  obtain ⟨hn,he⟩ := observed_totals c r y k s
  rw [harmonic _ _ ha,hn,he,(hm s).1,(hm s).2,learningValuation_eq_sampleAverage]
  rfl

include ha hm in
/-- Any positive history-dependent factor independent of the unknown
laws cancels. The posterior expectation uses the very same choices and
rewards as the normal posterior and harmonic path. -/
theorem common_history (w : Noise S) (y : ℕ → Y) (k : ℕ)
    {P : Measure (S → Y → ℝ)} (hP : ProductPrior a P) {b : ℝ} (hb : 0 < b) :
    let l := observations c y k
    let L := fun q => ENNReal.ofReal b * Bayesian.likelihood l q
    (∀ s j, post a l s j = a s j + (l.count (s,j) : ℝ)) ∧
    0 < (∫⁻ q, L q ∂P) ∧ (∫⁻ q, L q ∂P) ≠ ⊤ ∧
    ∃ Q, ProductPrior (post a l) Q ∧ IsProbabilityMeasure Q ∧
      (∀ f : (S → Y → ℝ) → ℝ≥0∞, Measurable f →
        (∫⁻ q, L q * f q ∂P) / (∫⁻ q, L q ∂P) = ∫⁻ q, f q ∂Q) ∧
      (fun s => ∫ q, weighted r q s ∂Q) = estimate w κ v₀ c (r ∘ y) k ∧
      estimate w κ v₀ c (r ∘ y) k = learningValuation κ v₀ c (r ∘ y) k := by
  intro l L
  obtain ⟨Q,hQ,hz,hf⟩ := hP.normalized ha l hb
  have hp := ha.post l
  refine ⟨post_shape l a,?_,?_,Q,hQ,hQ.probability hp,hf,?_,estimate_eq ..⟩
  · rw [show (∫⁻ q, L q ∂P) = ENNReal.ofReal (b * evidence a l) from hz]
    exact ENNReal.ofReal_pos.mpr (mul_pos hb (evidence_pos ha l))
  · exact hz.trans_ne ENNReal.ofReal_ne_top
  · rw [estimate_eq,← finite_mean κ v₀ c r ha hm y k]
    exact funext (hQ.expected hp r)

include ha hm in
theorem unvisited_class (w : Noise S) (y : ℕ → Y) {k : ℕ} {s : S}
    (hc : ∀ j < k, c j ≠ s) :
    post a (observations c y k) s = a s ∧
    prediction r (post a (observations c y k)) s = v₀ s ∧
    estimate w κ v₀ c (r ∘ y) k s = v₀ s := by
  have h : post a (observations c y k) s = a s := by
    funext j
    have hn : (s,j) ∉ observations c y k := by
      rintro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      exact hc i (List.mem_range.mp hi) (congrArg Prod.fst he)
    rw [post_shape,List.count_eq_zero_of_not_mem hn,Nat.cast_zero,add_zero]
  have hv : prediction r (post a (observations c y k)) s = v₀ s := by
    rw [← (hm s).2]
    simp only [prediction,weighted,shapeMass,h]
  rw [estimate_eq,← finite_mean κ v₀ c r ha hm y k]
  exact ⟨h,hv,hv⟩

end CQL.BayesianConnections
