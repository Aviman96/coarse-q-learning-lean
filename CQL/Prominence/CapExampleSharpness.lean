module

public import CQL.Prominence.CapExampleLimits

/-! G.11's strict gap for one randomized state, its transfer to every positive
coarse share, and the sharpness assertion of G.13, Appendix pp. 119, 122, 124. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CapExample

theorem eventual_randomization {ρ : Fraction} (hρ : 0 < (ρ : ℝ)) (hu : (ρ : ℝ) < 167/400)
    (τ : ℕ → Rule 3) (hcap : ∀ n, frequency (τ n) ≤ ρ)
    (hp : Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ))) :
    ∀ᶠ n in atTop, (τ n 0 : ℝ) ∈ Ioo 0 1 ∧ (τ n 2 : ℝ) ∈ Ioo 0 1 := by
  have ht := tendsto_pi_nhds.mp (policy_limit hρ τ hcap hp)
  have hlo : optimalSales ρ 0 ∈ Ioo 0 1 := by
    change 0 < 400 * effectiveCap ρ / 167 ∧ 400 * effectiveCap ρ / 167 < 1
    rw [effectiveCap,min_eq_left hu.le]
    constructor <;> linarith
  have hhi : optimalSales ρ 2 ∈ Ioo 0 1 := by
    change 0 < 101 * effectiveCap ρ / 167 ∧ 101 * effectiveCap ρ / 167 < 1
    rw [effectiveCap,min_eq_left hu.le]
    constructor <;> linarith
  exact ((ht 0).eventually (Ioo_mem_nhds hlo.1 hlo.2)).and ((ht 2).eventually (Ioo_mem_nhds hhi.1 hhi.2))

private theorem two_fractional {τ : Rule 3} (h0 : (τ 0 : ℝ) ∈ Ioo 0 1) (h2 : (τ 2 : ℝ) ∈ Ioo 0 1) :
    1 < fractionalCount τ :=
  Finset.one_lt_card.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩,
    2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,by decide⟩

private theorem coarseProfit_bounded (K : Set (Rule 3)) : BddAbove (coarseProfit '' K) := by
  refine ⟨1,fun _ ⟨τ,_,e⟩ => e ▸ ?_⟩
  have h := (limitSales_feasible_and_frequency market τ).1.1
  rw [coarseProfit,profit_three]
  linarith [(h 0).2,(h 1).2,(h 2).2]

theorem restricted_gap (ρ : Fraction) (hρ : 0 < (ρ : ℝ)) (hu : (ρ : ℝ) < 167/400) :
    sSup (coarseProfit '' {τ | permitted (some ρ) τ ∧ fractionalCount τ ≤ 1}) < optimum ρ := by
  let K := {τ : Rule 3 | permitted (some ρ) τ ∧ fractionalCount τ ≤ 1}
  have hmem : noProminence ∈ K := ⟨frequency_noProminence.le.trans ρ.2.1,by
    simp [fractionalCount,fractionalCoordinates,ruleVector,noProminence]⟩
  have hne := (Set.nonempty_of_mem hmem).image coarseProfit
  apply lt_of_le_of_ne (csSup_le hne (fun _ ⟨τ,hτ,he⟩ => he ▸ coarseProfit_le ρ hρ τ hτ.1))
  intro e
  obtain ⟨u,_,ht,hin⟩ := exists_seq_tendsto_sSup hne (coarseProfit_bounded K)
  choose τ hk he using hin
  have hs : Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ)) :=
    e ▸ ht.congr (fun n => (he n).symm)
  obtain ⟨n,hn⟩ := (eventual_randomization hρ hu τ (fun n => (hk n).1) hs).exists
  exact (two_fractional hn.1 hn.2).not_ge (hk n).2

private theorem population_image_sup (v : BranchFamily 3) (share : Fraction) (K : Set (Rule 3)) (hne : K.Nonempty) :
    sSup (populationProfit market v share none '' K) = share * sSup (coarseProfit '' K) + (1-(share:ℝ))/3000 := by
  let f := populationProfit market v share none
  let a := (1-(share:ℝ))/3000
  have hf (τ : Rule 3) : f τ = share * coarseProfit τ + a := population_profit v share τ
  have hc := coarseProfit_bounded K
  have hub : ∀ x ∈ f '' K, x ≤ share * sSup (coarseProfit '' K) + a := by
    rintro _ ⟨τ,hτ,rfl⟩
    rw [hf]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_csSup hc ⟨τ,hτ,rfl⟩) share.2.1) _
  apply le_antisymm (csSup_le (hne.image f) hub)
  obtain ⟨u,_,ht,hin⟩ := exists_seq_tendsto_sSup (hne.image coarseProfit) hc
  choose τ hτ hu using hin
  apply le_of_tendsto ((ht.const_mul (share:ℝ)).add_const a)
  exact .of_forall fun n => (show (share:ℝ)*u n + a = f (τ n) by rw [hf,hu n]).le.trans
    (le_csSup ⟨_,hub⟩ ⟨τ n,hτ n,rfl⟩)

theorem population_supremum (v : BranchFamily 3) (share ρ : Fraction) :
    policyValue (populationProfit market v share none) (some ρ) =
      share * optimum ρ + (1-(share:ℝ))/3000 := by
  rw [← profit_supremum,policyValue]
  exact population_image_sup v share _ ⟨noProminence,frequency_noProminence.le.trans ρ.2.1⟩

theorem sharp_cap (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ))
    (hρ : 0 < (ρ : ℝ)) (hu : (ρ : ℝ) < 167/400) :
    let f := populationProfit market v share none
    sSup (f '' {τ | permitted (some ρ) τ ∧ fractionalCount τ ≤ 1}) < policyValue f (some ρ) := by
  dsimp only
  rw [population_supremum,population_image_sup]
  · linarith only [mul_lt_mul_of_pos_left (restricted_gap ρ hρ hu) hs]
  · exact ⟨noProminence,frequency_noProminence.le.trans ρ.2.1,by
      simp [fractionalCount,fractionalCoordinates,ruleVector,noProminence]⟩

theorem population_nonattainment (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ))
    (hρ : 0 < (ρ : ℝ)) (τ : Rule 3) (hcap : frequency τ ≤ ρ) :
    populationProfit market v share none τ < policyValue (populationProfit market v share none) (some ρ) := by
  rw [population_supremum,population_profit]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (nonattainment ρ hρ τ hcap) hs) _

theorem population_tendsto_iff (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ)) (τ : ℕ → Rule 3) :
    Tendsto (populationProfit market v share none ∘ τ) atTop
      (𝓝 (policyValue (populationProfit market v share none) (some ρ))) ↔
      Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ)) := by
  rw [population_supremum]
  let a := (1-(share:ℝ))/3000
  have eqn (t : Rule 3) : populationProfit market v share none t = share * coarseProfit t + a := population_profit v share t
  constructor
  · intro h
    have hh := (h.sub_const a).div_const (share : ℝ)
    have elim (x : ℝ) : ((share:ℝ)*x+a-a)/(share:ℝ) = x := by rw [add_sub_cancel_right]; field_simp [hs.ne']
    rw [show (1-(share:ℝ))/3000 = a from rfl,elim] at hh
    exact hh.congr fun n => by simp only [Function.comp_apply,eqn,elim]
  · intro h
    exact ((h.const_mul (share:ℝ)).add_const a).congr fun n => (eqn _).symm

theorem population_policy_limit (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ))
    (hρ : 0 < (ρ : ℝ)) (τ : ℕ → Rule 3) (hcap : ∀ n, frequency (τ n) ≤ ρ)
    (hp : Tendsto (populationProfit market v share none ∘ τ) atTop
      (𝓝 (policyValue (populationProfit market v share none) (some ρ)))) :
    Tendsto (ruleVector ∘ τ) atTop (𝓝 (optimalSales ρ)) :=
  policy_limit hρ τ hcap ((population_tendsto_iff v share ρ hs τ).mp hp)

theorem population_eventual_randomization (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ))
    (hρ : 0 < (ρ : ℝ)) (hu : (ρ : ℝ) < 167/400) (τ : ℕ → Rule 3) (hcap : ∀ n, frequency (τ n) ≤ ρ)
    (hp : Tendsto (populationProfit market v share none ∘ τ) atTop
      (𝓝 (policyValue (populationProfit market v share none) (some ρ)))) :
    ∀ᶠ n in atTop, (τ n 0 : ℝ) ∈ Ioo 0 1 ∧ (τ n 2 : ℝ) ∈ Ioo 0 1 :=
  eventual_randomization hρ hu τ hcap ((population_tendsto_iff v share ρ hs τ).mp hp)

/-- The absolute profit gap is multiplied by the coarse share, including the zero-share case. -/
theorem population_gap_eq (v : BranchFamily 3) (share ρ : Fraction) :
    let K := {τ : Rule 3 | permitted (some ρ) τ ∧ fractionalCount τ ≤ 1}
    let f := populationProfit market v share none
    policyValue f (some ρ) - sSup (f '' K) =
      share * (policyValue coarseProfit (some ρ) - sSup (coarseProfit '' K)) := by
  dsimp only
  rw [population_supremum,profit_supremum,population_image_sup]
  · ring
  · exact ⟨noProminence,frequency_noProminence.le.trans ρ.2.1,by
      simp [fractionalCount,fractionalCoordinates,ruleVector,noProminence]⟩

theorem all_fine_selected (v : BranchFamily 3) (ρ : Fraction) (τ : Rule 3) :
    populationProfit market v 0 none τ = 1/3000 ∧
    (selectedMax (populationProfit market v 0 none) (some ρ) τ ↔ τ = noProminence) := by
  have hf (p : Rule 3) : populationProfit market v 0 none p = 1/3000 := by rw [population_profit]; norm_num
  have hm : policyMax (populationProfit market v 0 none) (some ρ) noProminence :=
    ⟨frequency_noProminence.le.trans ρ.2.1, fun p _ => (hf p).le.trans_eq (hf _).symm⟩
  refine ⟨hf τ,⟨fun h => ?_,fun h => h ▸ ?_⟩⟩
  · exact (zero_cap_policy _ ((h.2 _ hm).trans_eq frequency_noProminence)).1
  · exact ⟨hm,fun p _ => frequency_noProminence.le.trans (frequency_nonneg p)⟩

end CQL.Prominence.CapExample
