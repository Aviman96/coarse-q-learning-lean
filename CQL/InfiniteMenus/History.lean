module

public import CQL.InfiniteMenus.Stages
public import CQL.InfiniteMenus.Fields

/-!
# The observable process

Only the next conditional physical experiment is needed for the law
of all observations. The physical draw assumptions below are sufficient
even when the pre-period information contains additional past variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CQL.InfiniteMenus.Data
open Probability

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  (D : Data Z A S) {Ω : Type*}

/-- No state or representative identity is recorded in this sequence. -/
def observations (m : ℕ → Ω → Z) (c : ℕ → Ω → S) (r : ℕ → Ω → ℝ)
    (k : ℕ) (x : Ω) : Observation S := ((D.menu (m k x)).val,c k x,r k x)

variable [Fintype S] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]

/-- The physical transition conditional on the actual observed past. -/
structure Conditional (Y : ℕ → Ω → Observation S) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) : Prop where
  measurable : ∀ k, Measurable (Y k)
  step : ∀ k, HasStepLaw P (historyInfo Y k) (Y k)
    (fun x => D.experiment β (valueAtHistory κ v₀ (past Y k x)))

variable {P : Measure Ω} {Y : ℕ → Ω → Observation S}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {D}

theorem Conditional.finite (h : D.Conditional Y P β κ v₀) :
    D.finite.Conditional Y P β κ v₀ := by
  refine ⟨h.measurable,fun k => ?_⟩
  simpa only [D.experiment_eq] using h.step k

variable [MeasurableSingletonClass S]

theorem staged_history (D : Data Z A S) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)
    {m : ℕ → Ω → Z} {c : ℕ → Ω → S} {a : ℕ → Ω → A} {r : ℕ → Ω → ℝ}
    (hm : ∀ k, Measurable (m k)) (hc : ∀ k, Measurable (c k))
    (ha : ∀ k, Measurable (a k)) (hr : ∀ k, Measurable (r k))
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ k, F k ≤ mΩ)
    (hPast : ∀ k, historyInfo (D.observations m c r) k ≤ F k)
    (state : ∀ k, HasStepLaw P (F k) (m k) (fun _ => D.state))
    (choice : ∀ k, HasStepLaw P (F k ⊔ information (m k)) (c k)
      (fun x => classLaw β (valueAtHistory κ v₀ (past (D.observations m c r) k x))
        (D.menu (m k x)).val))
    (arm : ∀ k, HasStepLaw P (F k ⊔ information (m k) ⊔ information (c k)) (a k)
      (fun x => D.implement (c k x) (m k x)))
    (reward : ∀ k, HasStepLaw P (F k ⊔ information (m k) ⊔ information (c k) ⊔ information (a k))
      (r k) (fun x => D.reward (a k x))) :
    D.Conditional (D.observations m c r) P β κ v₀ := by
  refine ⟨fun k => ((D.measurable.comp (hm k)).subtype_val).prodMk ((hc k).prodMk (hr k)),?_⟩
  intro k
  let V (x : Ω) := valueAtHistory κ v₀ (past (D.observations m c r) k x)
  have hv : Measurable[historyInfo (D.observations m c r) k] V :=
    (measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)
  exact (D.staged_step β (hF k) (hv.mono (hPast k) le_rfl) (hm k) (hc k) (ha k)
    (state k) (choice k) (arm k) (reward k)).of_le (hPast k)
    (fun _ hB => (Measure.measurable_coe hB).comp ((D.measurable_experiment β).comp hv))

/-- The menu, class and reward stages of the finite reduced mechanism
are all valid on the physical process, on its own probability space. -/
theorem Conditional.reduced (h : D.Conditional Y P β κ v₀) :
    ReducedSampling D.finite.model D.finite.rewards P β κ v₀ Y := by
  have step (k : ℕ) : HasStepLaw P (historyInfo Y k) (Y k)
      (fun x => reducedStep D.finite.model D.finite.rewards β
        (valueAtHistory κ v₀ (past Y k x))) := by simpa only [D.reduction] using h.step k
  have hrows (k : ℕ) :
      HasStepLaw P (historyInfo Y k) (fun x => (Y k x).1)
        (fun _ => reducedMenuLaw D.finite.model) := by
    simpa only [reducedStep_menu_marginal,Function.comp_def] using
      (step k).map (measurable_fst (α := Finset S) (β := S × ℝ))
  refine ⟨h.measurable,hrows,?_,D.finite.reward_law h.finite⟩
  intro k
  let V (x : Ω) := valueAtHistory κ v₀ (past Y k x)
  have hv : Measurable[historyInfo Y k] V :=
    (measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)
  apply HasStepLaw.givenFinite (K := fun w x => classLaw β (V x) w)
    (W := fun _ => reducedMenuLaw D.finite.model)
    (measurable_past h.measurable k).comap_le (h.measurable k).fst (hrows k)
  · intro w B hB
    simp only [classLaw,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun s _ =>
      (((measurable_logit β w s).comp hv).ennreal_ofReal).mul measurable_const
  · intro w B hB H hH
    let C := ({w} : Set (Finset S)) ×ˢ (B ×ˢ (univ : Set ℝ))
    have hC : MeasurableSet C := (measurableSet_singleton w).prod (hB.prod MeasurableSet.univ)
    have he : (H ∩ (fun x => (Y k x).1) ⁻¹' {w}) ∩ (fun x => (Y k x).2.1) ⁻¹' B =
        H ∩ Y k ⁻¹' C := by ext x; simp [C,and_assoc]
    rw [he,(step k C hC).2 H hH]
    simp only [C,reducedStep_menu_choice _ _ _ _ _ hB,reducedMenuLaw_singleton,V]

theorem conditional_iff :
    D.Conditional Y P β κ v₀ ↔ ReducedSampling D.finite.model D.finite.rewards P β κ v₀ Y := by
  refine ⟨Conditional.reduced,fun h => ⟨h.measurable,fun k => ?_⟩⟩
  simp only [D.reduction]
  exact h.stepLaw k

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y' : ℕ → Ω' → Observation S}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Conditional.history (h : D.Conditional Y P β κ v₀)
    (h' : ReducedSampling D.finite.model D.finite.rewards Q β κ v₀ Y') :
    (∀ k, P.map (past Y k) = Q.map (past Y' k)) ∧
    P.map (fun x k => Y k x) = Q.map (fun x k => Y' k x) :=
  MenuRewards.Data.unique h.finite (conditional_iff.mpr h').finite

/-- Arbitrary almost sure observed path properties can be transferred
from a standard Borel finite realization. The physical space is unrestricted. -/
theorem Conditional.transfer [StandardBorelSpace Ω'] [Nonempty Ω']
    (h : D.Conditional Y P β κ v₀)
    (h' : ReducedSampling D.finite.model D.finite.rewards Q β κ v₀ Y')
    {p : (ℕ → Observation S) → Prop} (hp : ∀ᵐ x ∂Q, p (fun k => Y' k x)) :
    ∀ᵐ x ∂P, p (fun k => Y k x) :=
  h.finite.transfer (conditional_iff.mpr h').finite hp

end CQL.InfiniteMenus.Data
