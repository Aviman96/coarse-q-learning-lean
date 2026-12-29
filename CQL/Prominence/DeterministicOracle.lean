module

public import CQL.Prominence.DeterministicOutcomes
public import CQL.Welfare.EfficientGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The same-rule informed coarse oracle

Appendix G, lines 4593–4620 and 4702–4724, pp. 107–109 and main §4.1,
pp. 32–33. The pure ranking C ≻ H ≻ O maximizes payoff in both
supported rows of the high-only tree. The admissible set is the actual
F.1 closure of common-score logit profiles.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence

variable {J : ℕ} {M : Market J} {τ : Rule J} {K : ReducedTree (Fin 3)}

private def oracleChoice (ω : Finset (Fin 3)) : Fin 3 := if 1 ∈ ω then 1 else 0
private theorem choice_pair : oracleChoice promotedMenu = 0 := by decide
private theorem choice_full : oracleChoice Finset.univ = 1 := by decide

private theorem interior_menu_cases (hK : InteriorTree M τ K) (ω : Menu K.support) :
    ω.val = promotedMenu ∨ ω.val = Finset.univ := by
  have hm := (mass0_pos_iff K ω.val).2 ω.property
  by_cases hp : ω.val = promotedMenu
  · exact Or.inl hp
  by_cases hf : ω.val = Finset.univ
  · exact Or.inr hf
  rw [hK.1] at hm
  simp [hp, hf] at hm

private def oracleSelector (hK : InteriorTree M τ K) : Selector K.support := fun ω =>
  ⟨oracleChoice ω.val, by
    rcases interior_menu_cases hK ω with h | h <;> rw [h] <;> decide⟩

private theorem interior_supported_sum (hK : InteriorTree M τ K) (g : Finset (Fin 3) → ℝ) :
    ∑ ω : Menu K.support, K.parameters.mass ω * g ω.val =
      frequency τ * g promotedMenu + (1 - frequency τ) * g Finset.univ := by
  calc
    _ = ∑ ω, if h : ω ∈ K.support.menus then K.parameters.mass ⟨ω,h⟩ * g ω else 0 :=
      Finset.sum_attach_eq_sum_dite _ _
    _ = ∑ ω, mass0 K ω * g ω := Finset.sum_congr rfl (fun ω _ => by
      by_cases hs : ω ∈ K.support.menus <;> simp [hs])
    _ = _ := sum_interiorRows hK g

private theorem oracleSelector_strict (hK : InteriorTree M τ K) :
    IsStrictSelector K.support (![1, 2, 0] : Fin 3 → ℝ) (oracleSelector hK) := by
  intro ω s hs hne
  change s ≠ oracleChoice ω.val at hne
  change (![1,2,0] : Fin 3 → ℝ) s < ![1,2,0] (oracleChoice ω.val)
  rcases interior_menu_cases hK ω with hp | hf
  · rw [hp, choice_pair] at hne ⊢
    rw [hp] at hs
    fin_cases s <;> norm_num [promotedMenu] at *
  · rw [hf, choice_full] at hne ⊢
    fin_cases s <;> norm_num at *

private theorem oracleSelector_best (hK : InteriorTree M τ K)
    (ha : M.competitor < promotedMean M τ) (hb : competitiveMean M τ < M.competitor) :
    UniqueBest K (oracleSelector hK) := by
  have hk := hK
  obtain ⟨_, hpH, hpO, hfH, hfC, hfO⟩ := hk
  intro ω s hs hne
  change s ≠ oracleChoice ω.val at hne
  change payoff0 K ω.val s < payoff0 K ω.val (oracleChoice ω.val)
  rcases interior_menu_cases hK ω with hp | hf
  · rw [hp, choice_pair] at hne ⊢
    rw [hp] at hs
    have : s = 2 := (by decide : ∀ t : Fin 3, t ∈ promotedMenu → t ≠ 0 → t = 2) s hs hne
    rw [this, hpO, hpH]
    exact M.outside_lt_competitor.trans ha
  · rw [hf, choice_full] at hne ⊢
    rcases (by decide : ∀ t : Fin 3, t ≠ 1 → t = 0 ∨ t = 2) s hne with rfl | rfl
    · simpa only [hfH, hfC] using hb
    · simpa only [hfO, hfC] using M.outside_lt_competitor

/-- The optimal common-score policy and an explicit maximizing profile on every
realization of the two-row reduced tree. -/
def OracleAtHighOnly (M : Market J) (P : Finset (Fin J)) (value : ℝ) : Prop :=
  ∀ K, InteriorTree M (deterministicRule P) K →
    IsGreatest (CQL.welfare K '' commonScoreClosure K.support) value ∧
    ∃ σ ∈ commonScoreClosure K.support, CQL.welfare K σ = value ∧
      ∀ ω s, σ.val ω s = if s = (if 1 ∈ ω.val then 1 else 0) then 1 else 0

theorem oracle_of_promotedMean_gt {P : Finset (Fin J)}
    (hT : 0 < frequency (deterministicRule P)) (hT' : frequency (deterministicRule P) < 1)
    (ha : M.competitor < promotedMean M (deterministicRule P)) :
    OracleAtHighOnly M P (frequency (deterministicRule P) * promotedMean M (deterministicRule P) +
      (1 - frequency (deterministicRule P)) * M.competitor) := by
  intro K hK
  have hm := M.mean_lt_outside.trans M.outside_lt_competitor
  have hb := (competitiveMean_lt_mean hT hT' (hm.trans ha)).trans hm
  have hb' := oracleSelector_best hK ha hb
  have hs := oracleSelector_strict hK
  have hw : CQL.welfare K (pureProfile (oracleSelector hK)) =
      frequency (deterministicRule P) * promotedMean M (deterministicRule P) +
      (1 - frequency (deterministicRule P)) * M.competitor := by
    simp only [welfare_pureProfile, oracleSelector]
    rw [interior_supported_sum hK (fun ω => payoff0 K ω (oracleChoice ω))]
    rw [choice_pair, choice_full, hK.2.1, hK.2.2.2.2.1]
  have he : menuWelfare K = CQL.welfare K (pureProfile (oracleSelector hK)) := by
    simp only [welfare_pureProfile, menuWelfare, hb'.menuMax_eq]
  exact ⟨he.trans hw ▸ coarseWelfare_eq_menuWelfare_of_strictScore hb' hs ▸ isGreatest_coarseWelfare K,
    pureProfile _, hs.pureProfile_mem_commonScoreClosure, hw, fun _ _ => rfl⟩

/-- The displayed oracle ranking cannot be supported by a valuation equilibrium.
Both bought classes have positive mass, so balance calibrates H to the promoted
mean and C to its constant payoff. Full-menu greediness requires the reverse order. -/
theorem oracle_not_ve_of_promotedMean_gt (hK : InteriorTree M τ K)
    (hT : 0 < frequency τ) (hT' : frequency τ < 1) (ha : M.competitor < promotedMean M τ)
    (σ : ChoiceProfile K.support)
    (hσ : ∀ ω s, σ.val ω s = if s = (if 1 ∈ ω.val then 1 else 0) then 1 else 0)
    (v : Valuation (Fin 3)) : ¬ IsVE K v σ := by
  intro hv
  have sel (s : Fin 3) : selectionMass K σ s =
      frequency τ * (if s = oracleChoice promotedMenu then 1 else 0) +
        (1 - frequency τ) * (if s = oracleChoice Finset.univ then 1 else 0) := by
    rw [selectionMass_eq_sum_univ]
    simp_rw [hσ]
    exact interior_supported_sum hK (fun ω => if s = oracleChoice ω then 1 else 0)
  have rew (s : Fin 3) : profileRewardMass K σ s =
      frequency τ * ((if s = oracleChoice promotedMenu then 1 else 0) * payoff0 K promotedMenu s) +
      (1 - frequency τ) * ((if s = oracleChoice Finset.univ then 1 else 0) * payoff0 K Finset.univ s) := by
    rw [profileRewardMass_eq_sum_univ]
    simp_rw [hσ, mul_assoc]
    exact interior_supported_sum hK (fun ω => (if s = oracleChoice ω then 1 else 0) * payoff0 K ω s)
  have h0 := hv.2 0
  have h1 := hv.2 1
  rw [sel, rew, choice_pair, choice_full] at h0 h1
  norm_num [hK.2.1] at h0
  norm_num [hK.2.2.2.2.1] at h1
  have hv0 : v 0 = promotedMean M τ := mul_right_cancel₀ hT.ne' (h0.trans (mul_comm _ _))
  have hv1 : v 1 = M.competitor := mul_right_cancel₀ (sub_pos.mpr hT').ne' (h1.trans (mul_comm _ _))
  have hm : mass0 K Finset.univ = 1 - frequency τ := by
    rw [hK.1]
    simp [promotedMenu_ne_univ.symm]
  let full : Menu K.support := ⟨Finset.univ, (mass0_pos_iff K _).1 (hm ▸ sub_pos.mpr hT')⟩
  have hs : 0 < σ.val full 1 := by rw [hσ]; norm_num [full]
  have hle := (hv.1 full 1 hs).2 0 (Finset.mem_univ _)
  exact ha.not_ge (hv0 ▸ hv1 ▸ hle)

theorem two_oracle {M : Market 2} (h : TwoSetup M) :
    OracleAtHighOnly M {0} ((M.product 0 + M.competitor)/2) := by
  have ho := oracle_of_promotedMean_gt (P := {(0 : Fin 2)}) (by norm_num) (by norm_num)
    (by simpa [promotedMean_deterministicRule] using h.high)
  convert ho using 1
  norm_num [promotedMean_deterministicRule]
  ring

theorem three_oracle {M : Market 3} (h : ThreeSetup M) :
    OracleAtHighOnly M {0} ((M.product 0 + 2 * M.competitor)/3) := by
  have ho := oracle_of_promotedMean_gt (P := {(0 : Fin 3)}) (by norm_num) (by norm_num)
    (by simpa [promotedMean_deterministicRule] using h.high)
  convert ho using 1
  norm_num [promotedMean_deterministicRule]
  ring

theorem two_oracle_gap {M : Market 2} (h : TwoSetup M) :
    (M.product 0 + M.competitor)/2 - deterministicWelfare M {0} = (M.product 0 - M.competitor)/2 := by
  rw [(two_outcome h).welfare_high]
  ring

theorem three_oracle_gap {M : Market 3} (h : ThreeSetup M) :
    (M.product 0 + 2*M.competitor)/3 - deterministicWelfare M {0} = (M.product 0 - M.competitor)/3 := by
  rw [(three_outcome h).welfare_high]
  ring

end CQL.Prominence
