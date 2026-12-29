module

public import CQL.Prominence.RandomRegimes
public import CQL.Welfare.EfficientGraph
import Mathlib.Tactic.FinCases

/-! December G.6, lines 7525–7537. At each displayed implementation
the fixed-rule welfare attains the common-score oracle. The private
two-menu selector argument adapts DeterministicOracle to the weaker
promoted-row comparison against O. -/
@[expose] public section
noncomputable section
namespace CQL.Prominence.Uncapped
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
    (ha : M.outside < promotedMean M τ) (hb : competitiveMean M τ < M.competitor) :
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
    exact ha
  · rw [hf, choice_full] at hne ⊢
    rcases (by decide : ∀ t : Fin 3, t ≠ 1 → t = 0 ∨ t = 2) s hne with rfl | rfl
    · simpa only [hfH, hfC] using hb
    · simpa only [hfO, hfC] using M.outside_lt_competitor

theorem promoted_only_oracle (h : promotedOnly M τ) (hK : InteriorTree M τ K) :
    IsGreatest (CQL.welfare K '' commonScoreClosure K.support) (capWelfare M τ) ∧
    ∃ a : Selector K.support, IsStrictSelector K.support (![1,2,0] : Fin 3 → ℝ) a ∧
      pureProfile a ∈ commonScoreClosure K.support ∧
      CQL.welfare K (pureProfile a) = capWelfare M τ ∧
      ∀ ω, (a ω).val = if 1 ∈ ω.val then 1 else 0 := by
  have above := M.mean_lt_outside.trans h.2.2.1
  have hb := (competitiveMean_lt_mean h.1 h.2.1 above).trans
    (M.mean_lt_outside.trans M.outside_lt_competitor)
  have best := oracleSelector_best hK h.2.2.1 hb
  have strict := oracleSelector_strict hK
  have hw : CQL.welfare K (pureProfile (oracleSelector hK)) = capWelfare M τ := by
    simp only [welfare_pureProfile,oracleSelector]
    rw [interior_supported_sum hK (fun ω => payoff0 K ω (oracleChoice ω))]
    rw [choice_pair,choice_full,hK.2.1,hK.2.2.2.2.1,promoted_moment M τ h.1,
      capWelfare,h.sales_eq,h.shares.1,h.shares.2,welfare,mul_zero,add_zero]
    have eq : mean (fun i => M.product i * ruleVector τ i) = promotedMass M τ := by
      simp [promotedMass,ruleVector,mul_comm]
    rw [eq,mul_comm M.competitor]
  have he : menuWelfare K = CQL.welfare K (pureProfile (oracleSelector hK)) := by
    simp only [welfare_pureProfile,menuWelfare,best.menuMax_eq]
  exact ⟨he.trans hw ▸ coarseWelfare_eq_menuWelfare_of_strictScore best strict ▸ isGreatest_coarseWelfare K,
    oracleSelector hK,strict,strict.pureProfile_mem_commonScoreClosure,hw,fun _ => rfl⟩

end CQL.Prominence.Uncapped
