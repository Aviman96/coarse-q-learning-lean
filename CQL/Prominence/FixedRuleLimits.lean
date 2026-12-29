module

public import CQL.Prominence.RateLimits

/-!
# Purchase, profit and welfare limits for each fixed rule

Lemma G.2, (G.7)–(G.9), Appendix G, lines 4493–4571, PDF pp. 106–107.
State purchase probabilities converge jointly over the full real sensitivity
filter. The nonbrand shares are unconditional.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

structure Rates where
  valuation : ℝ
  promoted : ℝ
  competitive : ℝ

-- At endpoints both algebraic rate functions tend to zero; only the supported row is observed.
def limitRates (M : Market J) (τ : Rule J) : Rates :=
  let a := promotedMean M τ
  if frequency τ = 0 ∨ frequency τ = 1 then ⟨mean M.product, 0, 0⟩
  else if a < M.outside then ⟨a, 0, 0⟩
  else if a = M.outside then ⟨M.outside, 1 / 2, 0⟩
  else if a ≤ M.competitor then ⟨a, 1, 0⟩
  else ⟨M.competitor, 1, mixingRate M τ⟩

def limitSales (M : Market J) (τ : Rule J) : Fin J → ℝ :=
  let L := limitRates M τ
  sales τ L.promoted L.competitive

def limitCompetitor (M : Market J) (τ : Rule J) : ℝ :=
  (1 - frequency τ) * (1 - (limitRates M τ).competitive)
def limitOutside (M : Market J) (τ : Rule J) : ℝ :=
  frequency τ * (1 - (limitRates M τ).promoted)


theorem IsBranch.rate_table {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ} (hv : IsBranch M τ v) :
    Tendsto v atTop (𝓝 (limitRates M τ).valuation) ∧
    Tendsto (fun β => promotedRate M β (v β)) atTop (𝓝 (limitRates M τ).promoted) ∧
    Tendsto (fun β => competitiveRate M β (v β)) atTop (𝓝 (limitRates M τ).competitive) := by
  by_cases hend : frequency τ = 0 ∨ frequency τ = 1
  · have hc : Tendsto v atTop (𝓝 (mean M.product)) :=
      (tendsto_const_nhds (x := mean M.product)).congr (fun β => (hv.endpoint hend β).symm)
    simpa only [limitRates, ite_eq_left hend] using
      And.intro hc (And.intro (promotedRate_tendsto_zero hc M.mean_lt_outside)
        (competitiveRate_tendsto_zero hc (M.mean_lt_outside.trans M.outside_lt_competitor)))
  have hT := lt_of_le_of_ne (frequency_nonneg τ) (fun h => hend (Or.inl h.symm))
  have hT' := lt_of_le_of_ne (frequency_le_one M τ) (fun h => hend (Or.inr h))
  have hc := hv.valuation_tendsto hT
  simp only [limitRates, ite_eq_right hend]
  split_ifs with hlow heq hle
  · rw [min_eq_left (hlow.trans M.outside_lt_competitor).le] at hc
    exact ⟨hc, promotedRate_tendsto_zero hc hlow,
      competitiveRate_tendsto_zero hc (hlow.trans M.outside_lt_competitor)⟩
  · rw [heq, min_eq_left M.outside_lt_competitor.le] at hc
    exact ⟨hc, hv.promoted_tendsto_half hT hT' heq, competitiveRate_tendsto_zero hc M.outside_lt_competitor⟩
  · rw [min_eq_left hle] at hc
    have hA := promotedRate_tendsto_one hc (lt_of_le_of_ne (le_of_not_gt hlow) (Ne.symm heq))
    refine ⟨hc, hA, ?_⟩
    rcases hle.lt_or_eq with hlt | htie
    · exact competitiveRate_tendsto_zero hc hlt
    · have hR := hv.ratio_tendsto hT hT' htie.ge
      simp only [mixingRate, htie, sub_self, mul_zero, zero_div] at hR
      simp_rw [competitiveRate_eq]
      simpa only [mul_zero] using hA.mul hR
  · have hag := lt_of_not_ge hle
    rw [min_eq_right hag.le] at hc
    have hA := promotedRate_tendsto_one hc M.outside_lt_competitor
    refine ⟨hc, hA, ?_⟩
    simp_rw [competitiveRate_eq]
    simpa only [one_mul] using hA.mul (hv.ratio_tendsto hT hT' hag.le)

theorem IsBranch.sales_tendsto {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ} (hv : IsBranch M τ v) :
    Tendsto (fun β => finiteSales M τ β (v β)) atTop (𝓝 (limitSales M τ)) := by
  obtain ⟨_, hA, hB⟩ := hv.rate_table
  exact tendsto_pi_nhds.mpr fun i => (hA.const_mul (τ i : ℝ)).add (hB.const_mul (1-(τ i : ℝ)))

theorem competitorShare_eq (M : Market J) (τ : Rule J) (β : Sensitivity) (x : ℝ) :
    competitorShare M τ β x =
      (1-frequency τ) * (1 - competitiveRate M β x - expValue β M.outside / fullDenom M β x) := by
  unfold competitorShare competitiveRate
  field_simp [(fullDenom_pos M β x).ne']
  unfold fullDenom
  ring

theorem IsBranch.other_shares_tendsto {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ}
    (hv : IsBranch M τ v) :
    Tendsto (fun β => competitorShare M τ β (v β)) atTop (𝓝 (limitCompetitor M τ)) ∧
    Tendsto (fun β => outsideShare M τ β (v β)) atTop (𝓝 (limitOutside M τ)) := by
  obtain ⟨_, hA, hB⟩ := hv.rate_table
  have hO := full_outside_tendsto_zero M v
  constructor
  · simp_rw [competitorShare_eq]
    simpa only [sub_zero, limitCompetitor] using
      (((hB.const_sub 1).sub hO).const_mul (1-frequency τ))
  · simpa only [add_zero, mul_zero, limitOutside, outsideShare] using
      (((hA.const_sub 1).const_mul (frequency τ)).add (hO.const_mul (1-frequency τ)))

theorem weighted_mean_tendsto {d : Sensitivity → Fin J → ℝ} {D : Fin J → ℝ}
    (hd : Tendsto d atTop (𝓝 D)) (w : Fin J → ℝ) :
    Tendsto (fun β => mean (fun i => w i * d β i)) atTop (𝓝 (mean (fun i => w i * D i))) :=
  (tendsto_finsetSum Finset.univ (fun i _ => (tendsto_pi_nhds.mp hd i).const_mul (w i))).div_const (J : ℝ)

theorem IsBranch.profit_tendsto {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ} (hv : IsBranch M τ v) :
    Tendsto (fun β => profit M (finiteSales M τ β (v β))) atTop (𝓝 (profit M (limitSales M τ))) :=
  weighted_mean_tendsto hv.sales_tendsto M.margin

theorem IsBranch.welfare_tendsto {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ} (hv : IsBranch M τ v) :
    Tendsto (fun β => welfare M (finiteSales M τ β (v β))
      (competitorShare M τ β (v β)) (outsideShare M τ β (v β))) atTop
      (𝓝 (welfare M (limitSales M τ) (limitCompetitor M τ) (limitOutside M τ))) := by
  obtain ⟨hc, ho⟩ := hv.other_shares_tendsto
  exact ((weighted_mean_tendsto hv.sales_tendsto M.product).add (hc.const_mul M.competitor)).add
    (ho.const_mul M.outside)

end CQL.Prominence
