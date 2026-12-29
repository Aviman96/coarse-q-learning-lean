module

public import CQL.Prominence.Scalar
public import CQL.Prominence.Trees
import CQL.Core.ConstantTarget
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equilibria and state purchases on the actual reduced tree

Appendix G, (G.3)–(G.6) and Proposition G.1, part 1, PDF pp. 104–106.
These identifications hold for every reduced tree with the specified rows.
-/

@[expose] public section
noncomputable section

namespace CQL.Prominence
variable {J : ℕ} (M : Market J) (β : Sensitivity)

theorem logit_full (v : ℝ) (i : Fin 3) : logit β (fullVal M v) Finset.univ i =
    expValue β (fullVal M v i) / fullDenom M β v := by
  rw [logit_of_mem _ _ (Finset.mem_univ _)]
  congr 1
  simp [logitDenom, fullDenom, expValue, Fin.sum_univ_succ, fullVal]
  ring

theorem logit_pair (v : ℝ) (i : Fin 2) : logit β (pairVal M v) Finset.univ i =
    expValue β (pairVal M v i) / (expValue β v + expValue β M.outside) := by
  rw [logit_of_mem _ _ (Finset.mem_univ _)]
  congr 1
  simp [logitDenom, expValue, Fin.sum_univ_succ, pairVal]

theorem logit_promoted (v : ℝ) (i : Fin 3) (hi : i ∈ promotedMenu) :
    logit β (fullVal M v) promotedMenu i =
      expValue β (fullVal M v i) / (expValue β v + expValue β M.outside) := by
  rw [logit_of_mem _ _ hi]
  congr 1
  simp [logitDenom, promotedMenu, expValue, fullVal]

theorem logit_promoted_brand (v : ℝ) :
    logit β (fullVal M v) promotedMenu 0 = promotedRate M β v :=
  logit_promoted M β v 0 (by decide)

theorem logit_full_brand (v : ℝ) :
    logit β (fullVal M v) Finset.univ 0 = competitiveRate M β v := logit_full M β v 0

theorem promoted_outside_eq (v : ℝ) : expValue β M.outside / (expValue β v + expValue β M.outside) =
    1 - promotedRate M β v := by
  unfold promotedRate
  field_simp [(add_pos (expValue_pos β v) (expValue_pos β M.outside)).ne']
  ring

private theorem fixed_constant {S : Type*} [Fintype S] [DecidableEq S]
    {K : ReducedTree S} {c : Valuation S} (hc : ∀ z, assessment K β z = c) :
    ∃! z, IsSVE K β z := by
  refine ⟨c, (hc c).symm, fun z hz => ?_⟩
  exact (show z = assessment K β z from hz).trans (hc z)

section Interior
variable {M} {τ : Rule J} {K : ReducedTree (Fin 3)} (hK : InteriorTree M τ K)
include hK

theorem interior_constant_targets (z : Valuation (Fin 3)) :
    assessment K β z 1 = M.competitor ∧ assessment K β z 2 = M.outside := by
  have hc := assessment_mul_propensity K β z
  have hz : logit β z promotedMenu 1 = 0 := logit_of_notMem _ _ (by decide)
  constructor
  · apply mul_right_cancel₀ (propensity_pos K β z 1).ne'
    rw [hc, propensity_rows, rewardMass_rows, sum_interiorRows hK, sum_interiorRows hK,
      hz, hK.2.2.2.2.1]
    ring
  · apply mul_right_cancel₀ (propensity_pos K β z 2).ne'
    rw [hc, propensity_rows, rewardMass_rows, sum_interiorRows hK, sum_interiorRows hK,
      hK.2.2.1, hK.2.2.2.2.2]
    ring

theorem interior_brand_mass (v : ℝ) :
    propensity K β (fullVal M v) 0 = mean (finiteSales M τ β v) := by
  rw [propensity_rows, sum_interiorRows hK, finiteSales, mean_sales M,
    logit_promoted_brand, logit_full_brand]

theorem interior_brand_reward (hT : 0 < frequency τ) (hT' : frequency τ < 1) (v : ℝ) :
    rewardMass K β (fullVal M v) 0 = mean (fun i => M.product i * finiteSales M τ β v i) := by
  rw [rewardMass_rows, sum_interiorRows hK, finiteSales, mean_product_sales,
    logit_promoted_brand, logit_full_brand, hK.2.1, hK.2.2.2.1,
    ← competitive_moment M τ hT', ← promoted_moment M τ hT]
  ring

theorem interior_rival_mass (v : ℝ) :
    propensity K β (fullVal M v) 1 = competitorShare M τ β v := by
  rw [propensity_rows, sum_interiorRows hK, logit_of_notMem _ _ (show (1 : Fin 3) ∉ promotedMenu by decide),
    logit_full, mul_zero, zero_add]
  rfl

theorem interior_outside_mass (v : ℝ) :
    propensity K β (fullVal M v) 2 = outsideShare M τ β v := by
  rw [propensity_rows, sum_interiorRows hK, logit_promoted _ _ _ _ (by decide), logit_full]
  change frequency τ * (expValue β M.outside / _) + _ = _
  rw [promoted_outside_eq]
  rfl

theorem interior_brand_target (hT : 0 < frequency τ) (hT' : frequency τ < 1) (v : ℝ) :
    assessment K β (fullVal M v) 0 = target M τ β v := by
  apply mul_right_cancel₀ (propensity_pos K β (fullVal M v) 0).ne'
  rw [assessment_mul_propensity, interior_brand_reward β hK hT hT', interior_brand_mass β hK,
    target_mul_salesMass]

theorem interior_isSVE_iff (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (z : Valuation (Fin 3)) :
    IsSVE K β z ↔ z = fullVal M (z 0) ∧ z 0 = target M τ β (z 0) := by
  constructor
  · intro hz
    obtain ⟨hc, ho⟩ := interior_constant_targets β hK z
    have he : z = fullVal M (z 0) := by
      funext i
      fin_cases i
      · rfl
      · exact (congrFun hz 1).trans hc
      · exact (congrFun hz 2).trans ho
    exact ⟨he, (congrFun hz 0).trans
      ((congrArg (fun w => assessment K β w 0) he).trans (interior_brand_target β hK hT hT' _))⟩
  · rintro ⟨he, h⟩
    change z = assessment K β z
    calc
      z = fullVal M (z 0) := he
      _ = assessment K β (fullVal M (z 0)) := by
        funext i
        fin_cases i
        · exact h.trans (interior_brand_target β hK hT hT' _).symm
        · exact (interior_constant_targets β hK _).1.symm
        · exact (interior_constant_targets β hK _).2.symm
      _ = assessment K β z := congrArg (assessment K β) he.symm

theorem interior_existsUnique_isSVE (hT : 0 < frequency τ) (hT' : frequency τ < 1) :
    ∃! z, IsSVE K β z := by
  obtain ⟨v, hv, hu⟩ := existsUnique_fixed M τ β
  refine ⟨fullVal M v, (interior_isSVE_iff β hK hT hT' _).2 ⟨rfl, hv⟩, fun z hz => ?_⟩
  obtain ⟨he, h⟩ := (interior_isSVE_iff β hK hT hT' z).1 hz
  exact he.trans (congrArg (fullVal M) (hu _ h))

end Interior

variable {M} {τ : Rule J}

theorem singleFull_targets {K : ReducedTree (Fin 3)} (hK : SingleFullTree M K)
    (z : Valuation (Fin 3)) : assessment K β z = fullVal M (mean M.product) :=
  (assessment_of_full_availability K (by simp [hK.1]) β z).trans (funext hK.2)

theorem singlePair_targets {K : ReducedTree (Fin 2)} (hK : SinglePairTree M K)
    (z : Valuation (Fin 2)) : assessment K β z = pairVal M (mean M.product) :=
  (assessment_of_full_availability K (by simp [hK.1]) β z).trans (funext hK.2)

theorem singleFull_existsUnique {K : ReducedTree (Fin 3)} (hK : SingleFullTree M K) :
    ∃! z, IsSVE K β z := fixed_constant β (singleFull_targets β hK)

theorem singlePair_existsUnique {K : ReducedTree (Fin 2)} (hK : SinglePairTree M K) :
    ∃! z, IsSVE K β z := fixed_constant β (singlePair_targets β hK)

theorem singleFull_shares {K : ReducedTree (Fin 3)} (hK : SingleFullTree M K) (hT : frequency τ = 0)
    (v : ℝ) : (∀ i, finiteSales M τ β v i = logit β (fullVal M v) Finset.univ 0) ∧
    competitorShare M τ β v = propensity K β (fullVal M v) 1 ∧
    outsideShare M τ β v = propensity K β (fullVal M v) 2 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp [finiteSales, sales, (frequency_eq_zero_iff M τ).1 hT i, logit_full_brand]
  · rw [propensity_rows, sum_singleRow hK.1, logit_full]
    simp [competitorShare, hT, fullVal]
  · rw [propensity_rows, sum_singleRow hK.1, logit_full]
    simp [outsideShare, hT, fullVal]

theorem singlePair_shares {K : ReducedTree (Fin 2)} (hK : SinglePairTree M K) (hT : frequency τ = 1)
    (v : ℝ) : (∀ i, finiteSales M τ β v i = logit β (pairVal M v) Finset.univ 0) ∧
    competitorShare M τ β v = 0 ∧ outsideShare M τ β v = propensity K β (pairVal M v) 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [logit_pair]
    simp [finiteSales, sales, (frequency_eq_one_iff M τ).1 hT i, promotedRate, pairVal]
  · simp [competitorShare, hT]
  · rw [propensity_rows, sum_singleRow hK.1, logit_pair]
    simpa [outsideShare, hT, pairVal] using (promoted_outside_eq M β v).symm

end CQL.Prominence
