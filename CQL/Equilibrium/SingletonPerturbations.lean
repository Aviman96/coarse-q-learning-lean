module

public import CQL.Equilibrium.SingletonRanking

/-! Appendix D, lines 2747–2766, physical p. 81. Uniform VE conclusions
near a benchmark with equal singleton probabilities. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def singletonDistance (m : ℝ) : ℝ := univ.sup' (classes_nonempty T) (fun s => |mass0 T {s}-m|)

theorem singletonDistance_nonneg (m : ℝ) : 0 ≤ singletonDistance T m := by
  obtain ⟨i⟩ := T.support.nonempty_class
  exact (abs_nonneg _).trans (le_sup' (fun s => |mass0 T {s}-m|) (mem_univ i))

/-- The actual extrema satisfy the two quantitative robustness inequalities. -/
theorem perturbation_margin {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (close : singletonDistance T m < m^2/8) :
    let ε := singletonDistance T m
    (m-ε)^2-2*ε ≤ shareMargin T ∧ m^2/2 < (m-ε)^2-2*ε := by
  let ε := singletonDistance T m
  have en : 0 ≤ ε := singletonDistance_nonneg T m
  have ea (s : S) : |mass0 T {s}-m| ≤ ε := le_sup' (fun i => |mass0 T {i}-m|) (mem_univ s)
  have low : m-ε ≤ leastSingletonMass T := Finset.le_inf' _ _ (fun s _ => by linarith only [(abs_le.mp (ea s)).1])
  have top : largestSingletonMass T ≤ m+ε := Finset.sup'_le _ _ (fun s _ => by linarith only [(abs_le.mp (ea s)).2])
  have clos : ε < m^2/8 := close
  have em : 0 ≤ m-ε := by nlinarith only [clos, mul_nonneg hm.le (sub_nonneg.mpr hm1),hm.le]
  have squared := pow_le_pow_left₀ em low 2
  refine ⟨?_,?_⟩
  · change (m-ε)^2-2*ε ≤ (leastSingletonMass T)^2-(largestSingletonMass T-leastSingletonMass T)
    linarith only [squared,top,low]
  · change m^2/2 < (m-ε)^2-2*ε
    nlinarith only [clos,mul_nonneg (sub_nonneg.mpr hm1) en,sq_nonneg ε]

theorem perturbation_cutoff {m M : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (close : singletonDistance T m < m^2/8)
    (bounded : magnitude T ≤ M) : 0 < shareMargin T ∧ 2*magnitude T/shareMargin T ≤ 4*M/m^2 := by
  obtain ⟨lower,strict⟩ := perturbation_margin T hm hm1 close
  have m2 := sq_pos_of_pos hm
  have cm := strict.trans_le lower
  have hc : 0 < shareMargin T := (half_pos m2).trans cm
  refine ⟨hc,(div_le_div_iff₀ hc m2).2 ?_⟩
  have positive := (magnitude_nonneg T).trans bounded
  nlinarith only [mul_le_mul_of_nonneg_right bounded m2.le,mul_le_mul_of_nonneg_left cm.le positive]

/-- Both bounds are uniform over admissible probability and bounded-payoff
perturbations; the fixed environment determines its additional dynamic thresholds. -/
theorem perturbation_outcomes (full : FullMonotone T) (two : 2 ≤ Fintype.card S) {m M : ℝ}
    (hm : 0 < m) (hm1 : m ≤ 1) (close : singletonDistance T m < m^2/8) (bounded : magnitude T ≤ M) :
    (∀ z > 4*M/m^2, ∀ v q, IsVE (shift T z) v q → ∀ i j, v i = v j) ∧
    ∀ z < -(4*M/m^2), ∀ r, Represents r (rankingValues T r z) ∧ IsStrictVE (shift T z) (rankingValues T r z) := by
  obtain ⟨hc,bound⟩ := perturbation_cutoff T hm hm1 close bounded
  exact ⟨fun _ hz _ _ eq => all_equal_near T full two hc (bound.trans_lt hz) eq,
    fun _ hz => ranking_near_low T full two hc (hz.trans_le (neg_le_neg bound))⟩

theorem perturbation_open (m : ℝ) (single : ∀ s : S, {s} ∈ T.support.menus) :
    IsOpen {θ : Parameters T.support | singletonDistance ⟨T.support,θ⟩ m < m^2/8} := by
  apply isOpen_lt _ continuous_const
  change Continuous fun θ : Parameters T.support => (univ : Finset S).sup' (classes_nonempty T) (fun s => |mass0 ⟨T.support,θ⟩ {s}-m|)
  apply Continuous.finset_sup'_apply
  intro i _
  have row (θ : Parameters T.support) : mass0 (⟨T.support,θ⟩ : ReducedTree S) {i} = θ.mass ⟨{i},single i⟩ :=
    mass0_of_mem (⟨T.support,θ⟩ : ReducedTree S) (single i)
  change Continuous fun θ : Parameters T.support => |mass0 (⟨T.support,θ⟩ : ReducedTree S) {i}-m|
  simp only [row]
  exact (((continuous_apply (⟨{i},single i⟩ : Menu T.support)).comp (continuous_subtype_val.comp
    (parametersHomeomorphProd T.support).continuous.fst)).sub continuous_const).abs

theorem benchmark_mem_perturbation {m : ℝ} (hm : 0 < m) (same : ∀ s : S, mass0 T {s} = m) :
    singletonDistance T m < m^2/8 := by
  simp only [singletonDistance,same,sub_self,abs_zero,Finset.sup'_const]
  exact div_pos (sq_pos_of_pos hm) (by norm_num)

end CQL.HighSingleton
