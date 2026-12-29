module

public import CQL.Prominence.PhysicalOutcomes
public import CQL.Prominence.FixedRuleLimits
public import CQL.Prominence.CostValue
public import CQL.Probability.MenuCalendar
import Mathlib.Tactic.Ring

/-!
# Charging for the offer, including when there is no brand purchase

The December 24 G.10 specification leaves the learning process unchanged.
The indicator uses the actual menu draw, before any choice is made.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Prominence.Physical
open Probability

variable {J : ℕ}

def offered (p : PhysicalMenu (Alternative J)) : ℝ :=
  if Sum.inr 0 ∈ p.val then 0 else 1

@[simp] theorem offered_promoted (i : Fin J) : offered (promoted i) = 1 := by
  simp [offered,promoted]

@[simp] theorem offered_competitive (i : Fin J) : offered (competitive i) = 0 := by
  simp [offered,competitive]

theorem offer_mass (τ : Rule J) :
    ∑ p, menuMass τ p * offered p = frequency τ := by
  rw [sum_menuMass]
  simp [frequency]

variable (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J)) (β : Sensitivity)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Fin 3)}
  {κ : Prior (Fin 3)} {v₀ : Valuation (Fin 3)} {M₂ : ℝ}

def netFlow (c : ℝ) (p : PhysicalMenu (Alternative J)) (a : Alternative J) : ℝ :=
  cashFlow M a - c * offered p

theorem charge_on_rejection (c : ℝ) (i : Fin J) :
    netFlow M c (promoted i) (.inr 1) = -c ∧
    netFlow M c (promoted i) (.inl i) = M.margin i - c ∧
    netFlow M c (competitive i) (.inl i) = M.margin i := by
  simp [netFlow,cashFlow]

theorem offer_dates (hs : ObjectiveSampling (market M τ K) R X P β κ v₀) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, offered (X.menu k x)) / n)
      atTop (𝓝 (frequency τ)) := by
  rw [← offer_mass τ]
  exact hs.menu_average offered

def finiteNet (c : ℝ) : ℝ :=
  profit M (finiteSales M τ β (equilibriumBranch M τ β)) - c * frequency τ

theorem calendar (hs : ObjectiveSampling (market M τ K) R X P β κ v₀)
    (hm : RewardMoments (market M τ K) R M₂) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, offered (X.menu k x)) / n)
        atTop (𝓝 (frequency τ)) ∧ ∀ c : ℝ,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, netFlow M c (X.menu k x) (X.arm k x)) / n)
        atTop (𝓝 (finiteNet M τ β c)) := by
  filter_upwards [offer_dates M τ K β hs,realized M τ K β hs hm] with x ho hp
  refine ⟨ho,fun c => ?_⟩
  refine (hp.2.2.2.1.sub (ho.const_mul c)).congr' (.of_forall fun n => ?_)
  simp only [netFlow,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem evaluation (c : ℝ) :
    Tendsto (fun β => finiteNet M τ β c) atTop (𝓝 (netProfit M c τ)) :=
  (equilibriumBranch_isBranch M τ).profit_tendsto.sub_const (c * frequency τ)

end CQL.Prominence.Physical
