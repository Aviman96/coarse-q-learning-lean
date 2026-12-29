module

public import CQL.Prominence.CapWelfareLimits

/-! Sharp welfare along actual capped policies, common neutrality and a uniform
strict welfare loss under strict superiority of the direct program, Appendix G.10. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem cap_welfare_sharp_sequence (M : Market J) (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) :
    ∃ r : ℕ → Rule J, capApproaching M ρ r ∧ (∀ n, fractionalCount (r n) ≤ 2) ∧
      Tendsto (capWelfare M ∘ r) atTop (𝓝 (M.competitor-optimalSalesGap M ρ)) := by
  suffices raw : ∃ p : ℕ → Rule J, capApproaching M ρ p ∧
      Tendsto (capWelfare M ∘ p) atTop (𝓝 (M.competitor-optimalSalesGap M ρ)) by
    obtain ⟨p,hp,w⟩ := raw
    obtain ⟨r,hr,keep⟩ := cap_approach_sparse M ρ p hp
    exact ⟨r,hr,fun n => (keep n).1,w.congr fun n => (keep n).2.symm⟩
  rcases (optimalDirectSales M ρ).eq_empty_or_nonempty with empty|existsDirect
  · have cmp : directValue M ρ ≤ competitorValue M ρ := by
      by_contra! h
      have winner := (optimalDirect_nonempty_iff M ρ).2 ((cap_value_eq_max M ρ).trans (max_eq_left h.le)).symm
      exact Set.not_nonempty_empty (empty ▸ winner)
    obtain ⟨p,hp,he,hw⟩ := (neutral_attainment_iff M ρ).2 cmp
    rw [optimalSalesGap_empty M ρ empty,sub_zero]
    exact ⟨fun _ => p,⟨fun _ => hp,he ▸ tendsto_const_nhds⟩,hw ▸ tendsto_const_nhds⟩
  · obtain ⟨d,hd,gap⟩ := (maximum_optimalSalesGap M ρ existsDirect).1
    obtain ⟨p,hp,sales⟩ := capped_direct_approximation M ρ hρ d hd.1
    have objective := ((continuous_cap_objective M).tendsto d).comp sales
    have loss := ((continuous_salesGap M).tendsto d).comp sales
    refine ⟨p,⟨fun n => (hp n).1,?_⟩,?_⟩
    · exact hd.2 ▸ objective
    · rw [← gap]
      apply (tendsto_const_nhds.sub loss).congr
      intro n
      exact (welfare_of_strict_surplus M _ ((hp n).2.2.2 ▸ (hp n).2.2.1)).symm

theorem cap_all_neutral_iff (M : Market J) (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) (pos : 0 < capValue M ρ) :
    (∀ p : ℕ → Rule J, capApproaching M ρ p → Tendsto (capWelfare M ∘ p) atTop (𝓝 M.competitor)) ↔ optimalSalesGap M ρ = 0 := by
  constructor
  · intro allNeutral
    obtain ⟨p,hp,_,lim⟩ := cap_welfare_sharp_sequence M ρ hρ
    have same := tendsto_nhds_unique (allNeutral p hp) lim
    linarith
  · intro hg p hp
    apply tendsto_order.mpr
    exact ⟨fun b hb => eventual_welfare_lower M ρ p hp pos (by simpa [hg] using hb),
      fun b hb => .of_forall fun n => (capWelfare_le M (p n)).trans_lt hb⟩

theorem cap_neutral_of_competitor_wins (M : Market J) (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) (pos : 0 < capValue M ρ)
    (winner : directValue M ρ < competitorValue M ρ) :
    ∀ p : ℕ → Rule J, capApproaching M ρ p → Tendsto (capWelfare M ∘ p) atTop (𝓝 M.competitor) := by
  apply (cap_all_neutral_iff M ρ hρ pos).2
  apply optimalSalesGap_empty M ρ
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  have eq := (optimalDirect_nonempty_iff M ρ).1 h
  rw [cap_value_eq_max,max_eq_right winner.le] at eq
  exact winner.ne eq

theorem cap_uniform_loss_of_direct_wins (M : Market J) (ρ : Fraction) (winner : competitorValue M ρ < directValue M ρ)
    (pos : 0 < capValue M ρ) : ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℕ → Rule J, capApproaching M ρ p →
      ∀ᶠ n in atTop, capWelfare M (p n) ≤ M.competitor-δ := by
  have value := (cap_value_eq_max M ρ).trans (max_eq_left winner.le)
  have allPos : ∀ d ∈ optimalDirectSales M ρ, 0 < salesGap M d := by
    intro d hd
    refine lt_of_le_of_ne (salesGap_nonnegative M hd.1.2.2.2) (fun zero => ?_)
    have scale : 0 ≤ (J:ℝ)-(J:ℝ)*ρ := sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left ρ.2.2 M.card_pos.le)
    have competitor : d ∈ cappedCompetitor M ρ := ⟨hd.1.1,(salesGap_zero_iff M d).1 zero.symm,fun i =>
      (sub_le_self _ (mul_nonneg scale (hd.1.1 i).1)).trans hd.1.2.1⟩
    exact winner.not_ge ((hd.2.trans value).symm.le.trans ((competitor_maximum M ρ).2 ⟨_,competitor,rfl⟩))
  obtain ⟨a,ha,minimum⟩ := (compact_optimalDirectSales M ρ).exists_isMinOn ((optimalDirect_nonempty_iff M ρ).2 value.symm) (continuous_salesGap M).continuousOn
  have positive := allPos a ha
  let δ := salesGap M a/2
  have strict : δ < salesGap M a := by dsimp [δ]; linarith
  refine ⟨δ,by dsimp [δ]; positivity,?_⟩
  intro p hp
  have bound := eventually_in_optimal_neighborhood M ρ p hp {d | δ < salesGap M d} (isOpen_lt continuous_const (continuous_salesGap M)) (by
    intro d hd eq
    rcases hd with hd|hd
    · exact strict.trans_le (minimum ⟨hd,eq⟩)
    · exact (winner.not_ge ((eq.trans value).symm.le.trans ((competitor_maximum M ρ).2 ⟨_,hd,rfl⟩))).elim)
  filter_upwards [bound,eventually_welfare_identity M ρ p hp pos] with n hn eq
  change δ < salesGap M (limitSales M (p n)) at hn
  linarith

end CQL.Prominence
