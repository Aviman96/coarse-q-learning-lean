module

public import CQL.Prominence.PhysicalLearning
public import CQL.Prominence.PhysicalArmValues
public import CQL.Probability.ArmCalendar
import Mathlib.Tactic.Ring

/-! Appendix G, (G.5)–(G.6), physical pp. 105–106. The source's long-run
profit and payoff are actual ordinary calendar averages on a sampled market.
The state-specific brand shares carry the uniform state probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Prominence.Physical
open Probability
variable {J : ℕ} (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J)) (β : Sensitivity)

theorem expected_arm (v : ℝ) (f : Alternative J → ℝ) :
    armExpectation (market M τ K) β (fullVal M v) f =
      (mean fun i => f (.inl i)*finiteSales M τ β v i) +
      f (.inr 0)*competitorShare M τ β v + f (.inr 1)*outsideShare M τ β v := by
  let A := promotedRate M β v
  let B := competitiveRate M β v
  let C := expValue β M.competitor/fullDenom M β v
  let O := expValue β M.outside/fullDenom M β v
  have P (i : Fin J) : (∑ s, logit β (fullVal M v) ((promoted i).val.image classOf) s *
      physicalMean K f (promoted i) s) = A*f (.inl i)+(1-A)*f (.inr 1) := by
    rw [promoted_image,Fin.sum_univ_three,logit_promoted_brand,logit_of_notMem _ _ (show (1:Fin 3) ∉ promotedMenu by decide),
      logit_promoted M β v 2 (by decide),(arm_values K f i).1,(arm_values K f i).2.1]
    change _ + 0*_ + (expValue β M.outside/_)*_ = _
    rw [promoted_outside_eq]
    ring
  have Q (i : Fin J) : (∑ s, logit β (fullVal M v) ((competitive i).val.image classOf) s *
      physicalMean K f (competitive i) s) = B*f (.inl i)+C*f (.inr 0)+O*f (.inr 1) := by
    rw [competitive_image,Fin.sum_univ_three,logit_full_brand,logit_full,logit_full,
      (arm_values K f i).2.2.1,(arm_values K f i).2.2.2.1,(arm_values K f i).2.2.2.2]
    rfl
  change (∑ p, menuMass τ p * ∑ s, logit β (fullVal M v) (p.val.image classOf) s * physicalMean K f p s) = _
  rw [sum_menuMass]
  simp_rw [P,Q]
  have e : (mean fun i => (τ i:ℝ)*(A*f (.inl i)+(1-A)*f (.inr 1))+
      (1-(τ i:ℝ))*(B*f (.inl i)+C*f (.inr 0)+O*f (.inr 1))) =
      (mean fun i => f (.inl i)*finiteSales M τ β v i)+
      (mean fun i => (1-(τ i:ℝ))*(C*f (.inr 0)+O*f (.inr 1)))+
      (mean fun i => (τ i:ℝ)*((1-A)*f (.inr 1))) := by
    rw [← mean_add,← mean_add]
    apply congrArg mean; funext i; unfold finiteSales sales; dsimp [A,B]; ring
  rw [e,mean_mul_const,mean_mul_const,mean_complement M τ]
  change _ + (1-frequency τ)*_ + frequency τ*_ = _ + _*((1-frequency τ)*C) + _*(frequency τ*(1-A)+(1-frequency τ)*O)
  ring

def cashFlow : Alternative J → ℝ := Sum.elim M.margin (fun _ => 0)

def armIndicator (a : Alternative J) (b : Alternative J) : ℝ := if b=a then 1 else 0

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Fin 3)}
  {κ : Prior (Fin 3)} {v₀ : Valuation (Fin 3)} {M₂ : ℝ}

/-- The product-state sales, rival and outside shares, realized platform
profit and the actually sampled consumer payoff on one probability-one event. -/
theorem realized (hs : ObjectiveSampling (market M τ K) R X P β κ v₀)
    (hm : RewardMoments (market M τ K) R M₂) :
    let v := equilibriumBranch M τ β
    let d := finiteSales M τ β v
    let c := competitorShare M τ β v
    let o := outsideShare M τ β v
    ∀ᵐ x ∂P,
      (∀ i : Fin J, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x))/n) atTop (𝓝 (d i/J))) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 0) (X.arm k x))/n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 1) (X.arm k x))/n) atTop (𝓝 o) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, cashFlow M (X.arm k x))/n) atTop (𝓝 (profit M d)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x)/n) atTop (𝓝 (welfare M d c o)) := by
  let v := equilibriumBranch M τ β
  let d := finiteSales M τ β v
  let c := competitorShare M τ β v
  let o := outsideShare M τ β v
  have stable := learning M τ K β hs hm
  have avg (f : Alternative J → ℝ) := hs.arm_average (fullVal M v) stable f
  have base (f : Alternative J → ℝ) : ∀ᵐ x ∂P,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (X.arm k x))/n) atTop
      (𝓝 ((mean fun i => f (.inl i)*d i)+f (.inr 0)*c+f (.inr 1)*o)) := by
    simpa only [expected_arm] using avg f
  have hi (i : Fin J) : ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x))/n)
      atTop (𝓝 (d i/J)) := by
    simpa [armIndicator,ite_mul,mean] using base (armIndicator (.inl i))
  have hC := base (armIndicator (.inr 0))
  have hO := base (armIndicator (.inr 1))
  have hp := base (cashFlow M)
  have hr := base (utility M)
  filter_upwards [ae_all_iff.mpr hi,hC,hO,hp,hr,hs.reward_arm_average hm] with x hbrand hc ho hprofit hreward noise
  refine ⟨hbrand,?_,?_,?_,?_⟩
  · simpa [armIndicator,mean] using hc
  · simpa [armIndicator,mean] using ho
  · simpa [cashFlow,profit] using hprofit
  · have eq : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, utility M (X.arm k x))/n)
        atTop (𝓝 (welfare M d c o)) := by simpa [utility,welfare] using hreward
    have hh := eq.add noise
    rw [add_zero] at hh
    apply hh.congr
    intro n
    change _ + (∑ k ∈ Finset.range n, (reward X k x-utility M (X.arm k x)))/_ = _
    rw [Finset.sum_sub_distrib,sub_div]; ring

end CQL.Prominence.Physical
