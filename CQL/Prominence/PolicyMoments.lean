module

public import CQL.Prominence.PolicyData
public import CQL.Prominence.Trees
public import CQL.Core.Dynamics

/-! G.12(i), PDF pp. 122–123. Exact preservation of the three coarse fields,
aggregate shares and expected welfare on the two-moment fiber. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL.Prominence

variable {J : ℕ}

def Tree3 (M : Market J) (τ : Rule J) (K : ReducedTree (Fin 3)) : Prop :=
  (0 < frequency τ ∧ frequency τ < 1 ∧ InteriorTree M τ K) ∨ (frequency τ = 0 ∧ SingleFullTree M K)

def SameDrifts {n : ℕ} (K L : ReducedTree (Fin n)) : Prop :=
  ∀ β, normalizedDrift K β = normalizedDrift L β ∧ jointDrift K β = jointDrift L β ∧
    sufficientDrift K β = sufficientDrift L β

def Preserved (M : Market J) (v : BranchFamily J) (τ z : Rule J) : Prop :=
  frequency z = frequency τ ∧ promotedMass M z = promotedMass M τ ∧
  (∀ K L, Tree3 M τ K → Tree3 M z L → SameDrifts K L) ∧
  (frequency τ = 1 → ∀ K L, SinglePairTree M K → SinglePairTree M L → SameDrifts K L) ∧
  ∀ e, coarseOutcome M v z e = coarseOutcome M v τ e

private theorem drifts_of_rows {n : ℕ} {K L : ReducedTree (Fin n)}
    (hm : ∀ ω, mass0 K ω = mass0 L ω)
    (hpay : ∀ ω, mass0 K ω ≠ 0 → ∀ s ∈ ω, payoff0 K ω s = payoff0 L ω s) : SameDrifts K L := by
  intro β
  have hp (v : Valuation (Fin n)) : propensity K β v = propensity L β v := by
    funext s
    simp only [propensity_rows,hm]
  have hr (v : Valuation (Fin n)) : rewardMass K β v = rewardMass L β v := by
    funext s
    rw [rewardMass_rows,rewardMass_rows]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : mass0 K ω = 0
    · rw [← hm ω,h]; simp
    by_cases hs : s ∈ ω
    · rw [hpay ω h s hs, hm]
    · simp [logit_of_notMem β v hs]
  have ha (v : Valuation (Fin n)) : assessment K β v = assessment L β v := by
    funext s
    simp only [assessment, hp, hr]
  exact ⟨by funext v; simp only [normalizedDrift, ha],
    by funext z; simp only [jointDrift, normalizedDrift, ha, hp],
    by funext z; simp only [sufficientDrift, hp, hr]⟩

private theorem single_drifts {n : ℕ} {K L : ReducedTree (Fin n)} (u : Fin n → ℝ)
    (hK : (∀ ω, mass0 K ω = if ω = Finset.univ then 1 else 0) ∧ ∀ i, payoff0 K Finset.univ i = u i)
    (hL : (∀ ω, mass0 L ω = if ω = Finset.univ then 1 else 0) ∧ ∀ i, payoff0 L Finset.univ i = u i) :
    SameDrifts K L := by
  apply drifts_of_rows (fun ω => (hK.1 ω).trans (hL.1 ω).symm)
  intro ω hn s _
  by_cases h : ω = Finset.univ
  · subst ω; exact (hK.2 s).trans (hL.2 s).symm
  · exact (hn (by simp [hK.1,h])).elim

private theorem interior_drifts {M : Market J} {τ : Rule J} {K L : ReducedTree (Fin 3)}
    (hK : InteriorTree M τ K) (hL : InteriorTree M τ L) : SameDrifts K L := by
  obtain ⟨km,k0,k2,ka,kb,kc⟩ := hK
  obtain ⟨lm,l0,l2,la,lb,lc⟩ := hL
  apply drifts_of_rows (fun ω => (km ω).trans (lm ω).symm)
  intro ω hn s hs
  by_cases h : ω = promotedMenu
  · subst ω
    fin_cases s <;> simp_all [promotedMenu]
  by_cases f : ω = Finset.univ
  · subst ω
    fin_cases s <;> simp_all
  exact (hn (by simp [km,h,f])).elim

theorem family_value_of_moments {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    {τ z : Rule J} (hT : frequency z = frequency τ) (hU : promotedMass M z = promotedMass M τ)
    (β : Sensitivity) : v z β = v τ β := by
  exact (existsUnique_fixed M τ β).unique (by simpa only [target, scalarDenom,hU,hT] using hv z β) (hv τ β)

theorem rates_of_moments {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    {τ z : Rule J} (hT : frequency z = frequency τ) (hU : promotedMass M z = promotedMass M τ)
    (e : Evaluation) : coarseRates M v z e = coarseRates M v τ e := by
  cases e with
  | none =>
    have he : v z = v τ := funext (family_value_of_moments hv hT hU)
    have hz := (hv z).rate_table
    rw [he] at hz
    have ht := (hv τ).rate_table
    have extRates (a b : Rates) (h₁ : a.valuation = b.valuation) (h₂ : a.promoted = b.promoted)
        (h₃ : a.competitive = b.competitive) : a = b := by cases a; cases b; simp_all
    exact extRates _ _ (tendsto_nhds_unique hz.1 ht.1) (tendsto_nhds_unique hz.2.1 ht.2.1)
      (tendsto_nhds_unique hz.2.2 ht.2.2)
  | some β => simp only [coarseRates, family_value_of_moments hv hT hU]

theorem preserved_of_moments {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    {τ z : Rule J} (hT : frequency z = frequency τ) (hU : promotedMass M z = promotedMass M τ) :
    Preserved M v τ z := by
  refine ⟨hT,hU,?_,fun _ _ _ => single_drifts _,?_⟩
  · intro K L hk hl
    have hl' : Tree3 M τ L := by simpa only [Tree3,InteriorTree,promotedMean,competitiveMean,hT,hU] using hl
    rcases hk with ⟨hp,_,hk⟩ | ⟨hz,hk⟩ <;> rcases hl' with ⟨hp',_,hl⟩ | ⟨hz',hl⟩
    · exact interior_drifts hk hl
    · exact (hp.ne' hz').elim
    · exact (hp'.ne' hz).elim
    · exact single_drifts _ hk hl
  · intro e
    have he := rates_of_moments hv hT hU e
    have hl := rates_of_moments hv hT hU none
    change limitRates M z = limitRates M τ at hl
    cases e <;> simp only [coarseOutcome,he,mean_sales M,welfare,mean_product_sales,limitCompetitor,
      limitOutside,competitorShare,outsideShare,hT,hU,hl]

private theorem competitive_le_promoted (M : Market J) (β : Sensitivity) (x : ℝ) :
    competitiveRate M β x ≤ promotedRate M β x := by
  exact (div_le_one (promotedRate_pos M β x)).mp (ratio_mem M β x).2.le

theorem coarse_competitive_le_promoted {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (τ : Rule J) (e : Evaluation) : (coarseRates M v τ e).competitive ≤ (coarseRates M v τ e).promoted := by
  cases e with
  | some β => exact competitive_le_promoted M β _
  | none =>
    exact le_of_tendsto_of_tendsto ((hv τ).rate_table.2.2) ((hv τ).rate_table.2.1)
      (.of_forall fun β => competitive_le_promoted M β _)

end CQL.Prominence
