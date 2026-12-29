module

public import CQL.Prominence.RandomPhysicalFine
public import CQL.Prominence.PhysicalStateSales

/-! December G.7, lines 7610–7630. The fine consumer's actual identity
partition process. First take calendar time to infinity for a fixed rule
and fixed sensitivity, and then increase sensitivity. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Prominence.Uncapped
open Physical Probability
variable {J : ℕ} (M : Market J) (p : Rule J) (K : WithinClassKernel (@id (Alternative J)))
  (β : Sensitivity)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Alternative J)}
  {κ : Prior (Alternative J)} {v₀ : Valuation (Alternative J)} {M₂ : ℝ}

theorem fine_learning (hs : ObjectiveSampling (fineMarket M p K) R X P β κ v₀)
    (hm : RewardMoments (fineMarket M p K) R M₂) :
    ConvergesTo (fineMarket M p K) X P β κ v₀ ((fineMarket M p K).restrictValuation (utility M)) :=
  hs.homogeneous hm (utility M) (fun _ => rfl)

theorem fine_longrun (hs : ObjectiveSampling (fineMarket M p K) R X P β κ v₀)
    (hm : RewardMoments (fineMarket M p K) R M₂) :
    let d := fineSales M p (some β)
    let c := fineFiniteCompetitor M p β
    let o := fineFiniteOutside M p β
    ∀ᵐ x ∂P,
      (∀ i : Fin J,
        Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x))/n)
          atTop (𝓝 (d i/J)) ∧
        Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x)) /
          ∑ k ∈ Finset.range n, stateIndicator i (X.menu k x)) atTop (𝓝 (d i))) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 0) (X.arm k x))/n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 1) (X.arm k x))/n) atTop (𝓝 o) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, cashFlow M (X.arm k x))/n) atTop (𝓝 (profit M d)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x)/n) atTop (𝓝 (welfare M d c o)) := by
  let d := fineSales M p (some β)
  let c := fineFiniteCompetitor M p β
  let o := fineFiniteOutside M p β
  have learn := fine_learning M p K β hs hm
  have base (f : Alternative J → ℝ) : ∀ᵐ x ∂P,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (X.arm k x))/n) atTop
      (𝓝 ((mean fun i => f (.inl i)*d i)+f (.inr 0)*c+f (.inr 1)*o)) := by
    simpa only [fine_arm_expectation] using hs.arm_average (utility M) learn f
  have each (i : Fin J) : ∀ᵐ x ∂P,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x))/n)
        atTop (𝓝 (d i/J)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x)) /
        ∑ k ∈ Finset.range n, stateIndicator i (X.menu k x)) atTop (𝓝 (d i)) := by
    filter_upwards [base (armIndicator (.inl i)),hs.menu_average (stateIndicator i)] with x sales visits
    have share : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,armIndicator (.inl i) (X.arm k x))/n)
        atTop (𝓝 (d i/J)) := by simpa [armIndicator,ite_mul,mean] using sales
    change Tendsto _ _ (𝓝 (∑ ψ, menuMass p ψ * stateIndicator i ψ)) at visits
    rw [state_probability] at visits
    have rate := share.div visits (one_div_ne_zero M.card_pos.ne')
    rw [show (d i/J)/(1/(J:ℝ)) = d i by field_simp [M.card_pos.ne']] at rate
    refine ⟨share,rate.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_div_div_cancel_right₀ (show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne') _ _
  filter_upwards [ae_all_iff.mpr each,base (armIndicator (.inr 0)),base (armIndicator (.inr 1)),
    base (cashFlow M),base (utility M),hs.reward_arm_average hm] with x hi hc ho hp hr noise
  refine ⟨hi,?_,?_,?_,?_⟩
  · simpa [armIndicator,mean] using hc
  · simpa [armIndicator,mean] using ho
  · simpa [d,cashFlow,profit] using hp
  have h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, utility M (X.arm k x))/n)
      atTop (𝓝 (welfare M d c o)) := by simpa [utility,welfare] using hr
  have total := h.add noise
  rw [add_zero] at total
  apply total.congr
  intro n
  change _ + (∑ k ∈ Finset.range n, (reward X k x-utility M (X.arm k x)))/_ = _
  rw [Finset.sum_sub_distrib,sub_div]
  ring

end

theorem fine_evaluation_limits :
    Tendsto (fun b => fineSales M p (some b)) atTop (𝓝 (fineSales M p none)) ∧
    Tendsto (fineFiniteCompetitor M p) atTop (𝓝 (fineCompetitor M p)) ∧
    Tendsto (fineFiniteOutside M p) atTop (𝓝 (fineOutside M p)) ∧
    Tendsto (fun b => profit M (fineSales M p (some b))) atTop (𝓝 (profit M (fineSales M p none))) ∧
    Tendsto (fun b => welfare M (fineSales M p (some b)) (fineFiniteCompetitor M p b)
      (fineFiniteOutside M p b)) atTop (𝓝 (fineLimitWelfare M p)) := by
  have sales : Tendsto (fun b => fineSales M p (some b)) atTop (𝓝 (fineSales M p none)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((FineLimits.fine_promoted_limit M (M.product i)).const_mul (p i : ℝ)).add
      ((FineLimits.fine_competitive_limit M (M.product i)).const_mul (1-(p i : ℝ)))
  have comp (i : Fin J) : Tendsto
      (fun b => expValue b M.competitor / fullDenom M b (M.product i)) atTop
      (𝓝 (1-(fineRates M i none).2)) := by
    have lim := ((FineLimits.fine_competitive_limit M (M.product i)).const_sub 1).sub
      (full_outside_tendsto_zero M (fun _ => M.product i))
    rw [sub_zero] at lim
    apply lim.congr
    intro b
    simp only [competitiveRate]
    field_simp [(fullDenom_pos M b _).ne']
    unfold fullDenom
    ring
  have c : Tendsto (fineFiniteCompetitor M p) atTop (𝓝 (fineCompetitor M p)) :=
    (tendsto_finsetSum Finset.univ fun i _ => (comp i).const_mul (1-(p i : ℝ))).div_const (J:ℝ)
  have o : Tendsto (fineFiniteOutside M p) atTop (𝓝 (fineOutside M p)) := by
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    have a := (FineLimits.fine_promoted_limit M (M.product i)).const_sub 1
    have b := full_outside_tendsto_zero M (fun _ => M.product i)
    simpa only [fineRates,mul_zero,add_zero] using
      (a.const_mul (p i:ℝ)).add (b.const_mul (1-(p i:ℝ)))
  exact ⟨sales,c,o,weighted_mean_tendsto sales M.margin,
    ((weighted_mean_tendsto sales M.product).add (c.const_mul M.competitor)).add (o.const_mul M.outside)⟩

end CQL.Prominence.Uncapped
