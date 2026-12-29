module

public import CQL.Prominence.PhysicalOutcomes
public import CQL.Probability.MenuCalendar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Appendix G (G.5)–(G.6), physical pp. 105–106. Each physical menu
identifies its state. Conditional empirical sales use its actual visit count. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace CQL.Prominence.Physical
open Probability
variable {J : ℕ}

def stateIndicator (i : Fin J) (p : PhysicalMenu (Alternative J)) : ℝ :=
  if Sum.inl i ∈ p.val then 1 else 0

def stateBrandIndicator (i : Fin J) (p : PhysicalMenu (Alternative J)) (s : Fin 3) : ℝ :=
  if Sum.inl i ∈ p.val ∧ s=0 then 1 else 0

def stateCount {Ω : Type*} (X : Draws Ω (Alternative J) (Fin 3)) (i : Fin J) (x : Ω) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, stateIndicator i (X.menu k x)

def brandCount {Ω : Type*} (X : Draws Ω (Alternative J) (Fin 3)) (i : Fin J) (x : Ω) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, stateBrandIndicator i (X.menu k x) (X.choice k x)

theorem state_probability (τ : Rule J) (i : Fin J) :
    (∑ p, menuMass τ p * stateIndicator i p) = 1/(J:ℝ) := by
  rw [sum_menuMass]
  have e (j : Fin J) : (τ j:ℝ)*stateIndicator i (promoted j)+(1-(τ j:ℝ))*stateIndicator i (competitive j) =
      if j=i then 1 else 0 := by
    by_cases h : j=i <;> simp [h,stateIndicator,promoted,competitive,eq_comm (a:=i) (b:=j)]
  simp_rw [e]
  simp [mean]

theorem supported_menu {τ : Rule J} {p : PhysicalMenu (Alternative J)} (hp : 0 < menuMass τ p) :
    ∃ j, p = promoted j ∨ p = competitive j := by
  by_contra! h
  simp [menuMass,mean,fun j => (h j).1,fun j => (h j).2] at hp

private theorem agrees {τ : Rule J} (i : Fin J) {p : PhysicalMenu (Alternative J)} {s : Fin 3} {a : Alternative J}
    (hp : 0 < menuMass τ p) (ha : a ∈ representatives classOf p s) :
    stateBrandIndicator i p s = armIndicator (.inl i) a := by
  rw [representatives,Finset.mem_filter] at ha
  obtain ⟨ha,rfl⟩ := ha
  obtain ⟨j,rfl|rfl⟩ := supported_menu hp
  · rcases a with t | t
    · have h : t=j := by simpa [promoted] using ha
      subst t
      simp [stateBrandIndicator,promoted,classOf,armIndicator,eq_comm]
    · fin_cases t <;> simp [stateBrandIndicator,classOf,armIndicator]
  · rcases a with t | t
    · have h : t=j := by simpa [competitive] using ha
      subst t
      simp [stateBrandIndicator,competitive,classOf,armIndicator,eq_comm]
    · fin_cases t <;> simp [stateBrandIndicator,classOf,armIndicator]

variable (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J)) (β : Sensitivity)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Fin 3)}
  {κ : Prior (Fin 3)} {v₀ : Valuation (Fin 3)} {M₂ : ℝ}

/-- The true state frequencies equal the uniform prior despite state-dependent
promotion and learning. The actual number of state visits is eventually positive. -/
theorem state_frequency (hs : ObjectiveSampling (market M τ K) R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ i, Tendsto (fun n : ℕ => stateCount X i x n/n) atTop (𝓝 (1/(J:ℝ))) ∧
      ∀ᶠ n in atTop, 0 < stateCount X i x n := by
  rw [ae_all_iff]; intro i
  have H := hs.menu_average (stateIndicator i)
  change ∀ᵐ x ∂P, Tendsto (fun n : ℕ => stateCount X i x n/n) atTop (𝓝 (∑ p,menuMass τ p * stateIndicator i p)) at H
  rw [state_probability] at H
  filter_upwards [H] with x hx
  refine ⟨hx,?_⟩
  filter_upwards [hx.eventually_const_lt (one_div_pos.mpr M.card_pos)] with n hn
  by_contra! h
  exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg n))

/-- The state conditional sales use actual brand selections in the actual
state, divided by its own visit count. The other shares and the two payoffs
use calendar time. All statements hold on the same event at every fixed β. -/
theorem longrun (hs : ObjectiveSampling (market M τ K) R X P β κ v₀)
    (hm : RewardMoments (market M τ K) R M₂) :
    let v := equilibriumBranch M τ β
    let d := finiteSales M τ β v
    let c := competitorShare M τ β v
    let o := outsideShare M τ β v
    ∀ᵐ x ∂P,
      (∀ i : Fin J, Tendsto (fun n : ℕ => stateCount X i x n/n) atTop (𝓝 (1/(J:ℝ))) ∧
        (∀ᶠ n in atTop, 0 < stateCount X i x n) ∧
        Tendsto (fun n : ℕ => brandCount X i x n/n) atTop (𝓝 (d i/J)) ∧
        Tendsto (fun n : ℕ => brandCount X i x n / stateCount X i x n) atTop (𝓝 (d i))) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 0) (X.arm k x))/n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, armIndicator (.inr 1) (X.arm k x))/n) atTop (𝓝 o) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, cashFlow M (X.arm k x))/n) atTop (𝓝 (profit M d)) ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x)/n) atTop (𝓝 (welfare M d c o)) := by
  let v := equilibriumBranch M τ β
  let d := finiteSales M τ β v
  filter_upwards [realized M τ K β hs hm,state_frequency M τ K β hs,hs.positiveMenus,hs.implemented]
    with x H hx hmenu himpl
  refine ⟨fun i => ?_,H.2⟩
  have he (n : ℕ) : brandCount X i x n = ∑ k ∈ Finset.range n, armIndicator (.inl i) (X.arm k x) :=
    Finset.sum_congr rfl fun k _ => agrees i (hmenu k) (himpl k)
  have brand : Tendsto (fun n : ℕ => brandCount X i x n/n) atTop (𝓝 (d i/J)) := by
    simp_rw [he]; exact H.1 i
  refine ⟨(hx i).1,(hx i).2,brand,?_⟩
  have ratio := brand.div (hx i).1 (one_div_ne_zero M.card_pos.ne')
  rw [show (d i/J)/(1/(J:ℝ)) = d i by field_simp [M.card_pos.ne']] at ratio
  apply ratio.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_div_div_cancel_right₀ (show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne') _ _

end CQL.Prominence.Physical
