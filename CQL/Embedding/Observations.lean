module

public import CQL.Embedding.Objective
public import CQL.Probability.MenuCalendar
public import CQL.Probability.FrequencyLaw

/-!
# Deterministic arms and the conditional menu-choice law

For the objective realization with one alternative per incidence, the
realized arm identifies the entire period, including the observed reward.
The conditional mass of one arm is the menu mass times the actual logit.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CQL.Embedding.Objective
open Probability

variable {S Ω : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Reconstruct the physical draws of a deterministic tree from its chosen arms. -/
def coded (Y : ℕ → Ω → Arms T) : Draws Ω (Arms T) S where
  menu t x := row T (Y t x).1
  choice t x := label T (Y t x)
  arm := Y
  potential _ i _ := T.parameters.payoff i

def Explained (X : Draws Ω (Arms T) S) (x : Ω) : Prop :=
  ∀ t, X.menu t x = row T (X.arm t x).1 ∧ X.choice t x = label T (X.arm t x) ∧
    reward X t x = T.parameters.payoff (X.arm t x)

theorem arm_iff (i : Arms T) (X : Draws Ω (Arms T) S) {x : Ω} (hx : Explained T X x) (t : ℕ) :
    X.arm t x = i ↔ X.menu t x = row T i.1 ∧ X.choice t x = label T i := by
  rw [(hx t).1, (hx t).2.1, (row_injective T).eq_iff]
  generalize X.arm t x = j
  rcases j with ⟨a,⟨s,hs⟩⟩
  rcases i with ⟨b,⟨r,hr⟩⟩
  constructor
  · intro h
    exact ⟨congrArg Sigma.fst h,congrArg (label T) h⟩
  · rintro ⟨hab,hsr⟩
    change a = b at hab
    change s = r at hsr
    subst b r
    rfl

variable [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace (Arms T)] [MeasurableSingletonClass (Arms T)]

omit [MeasurableSingletonClass S] [MeasurableSingletonClass (Arms T)] in
theorem armInfo_le (X : Draws Ω (Arms T) S) (t : ℕ) :
    historyInfo X.arm t ≤ beforeMenu X t := by
  let : MeasurableSpace Ω := beforeMenu X t
  apply Measurable.comap_le
  exact measurable_pi_iff.mpr fun i => (historyInfo_eval (physical X) i.isLt).snd.snd.fst

omit [MeasurableSingletonClass S] in
theorem codedInfo_le (Y : ℕ → Ω → Arms T) (t : ℕ) :
    beforeMenu (coded T Y) t ≤ historyInfo Y t := by
  let : MeasurableSpace Ω := historyInfo Y t
  apply Measurable.comap_le
  apply measurable_pi_iff.mpr
  intro i
  exact (Measurable.of_discrete (f := fun a : Arms T =>
    (row T a.1, label T a, a, T.parameters.payoff a))).comp (historyInfo_eval Y i.isLt)

omit [MeasurableSingletonClass (Arms T)] in
theorem path_measurable (X : Draws Ω (Arms T) S) (κ : Prior S) (v₀ : Valuation S) (t : ℕ) :
    Measurable[beforeMenu X t] (pathValue X κ v₀ t) := by
  have h := ((measurable_valueAtHistory κ v₀ t).comp
    (comap_measurable (past (observed (canonical T) X) t))).mono
      (observedInfo_le_beforeMenu (canonical T) X t) le_rfl
  simp only [Function.comp_def, valueAtHistory_past] at h
  exact h

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω (Arms T) S} {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

omit [MeasurableSingletonClass S] [MeasurableSingletonClass (Arms T)] in
theorem explained [IsProbabilityMeasure P]
    (hs : ObjectiveSampling (canonical T) (rewards T) X P β κ v₀) :
    ∀ᵐ x ∂P, Explained T X x := by
  have hr : ∀ᵐ x ∂P, ∀ t i, X.potential t i x = T.parameters.payoff i :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr fun i =>
      (show HasLaw (X.potential t i) (Measure.dirac (T.parameters.payoff i)) P from
        hs.potentialLaw t i).ae_eq_of_dirac
  filter_upwards [hs.positiveMenus, hs.implemented, hr] with x hm hi hx
  intro t
  obtain ⟨ω,hω⟩ := (mass_pos T _).mp (hm t)
  have he := Finset.mem_filter.mp (hi t)
  have ha := he.1
  rw [hω, mem_row] at ha
  exact ⟨hω.trans (congrArg (row T) ha.symm), he.2.symm, hx t _⟩

omit [MeasurableSingletonClass (Arms T)] in
/-- The probability of each physical incidence, conditional on the actual
pre-menu information. -/
theorem incidence_event [IsProbabilityMeasure P]
    (hs : ObjectiveSampling (canonical T) (rewards T) X P β κ v₀)
    (t : ℕ) (i : Arms T) {H : Set Ω} (hH : MeasurableSet[beforeMenu X t] H) :
    P (H ∩ X.arm t ⁻¹' {i}) =
      ∫⁻ x in H, ENNReal.ofReal (T.parameters.mass i.1 *
        logit β (pathValue X κ v₀ t x) i.1.val (label T i)) ∂P := by
  let ψ := row T i.1
  let s := label T i
  let f := fun x => ENNReal.ofReal (logit β (pathValue X κ v₀ t x) i.1.val s)
  have hf : Measurable[beforeMenu X t] f :=
    ((measurable_logit β _ s).comp (path_measurable T X κ v₀ t)).ennreal_ofReal
  have hm : MeasurableSet[afterMenu X t] (H ∩ X.menu t ⁻¹' {ψ}) :=
    (show MeasurableSet[afterMenu X t] H from
      (show beforeMenu X t ≤ afterMenu X t from le_sup_left) _ hH).inter
        (menuKnown X t (measurableSet_singleton ψ))
  have he : H ∩ X.arm t ⁻¹' {i} =ᵐ[P] (H ∩ X.menu t ⁻¹' {ψ}) ∩ X.choice t ⁻¹' {s} := by
    filter_upwards [explained T hs] with x hx
    exact (and_congr_right fun _ => arm_iff T i X hx t).trans and_assoc.symm
  rw [measure_congr he, (hs.drawClass t {s} (measurableSet_singleton _)).2 _ hm]
  calc
    _ = ∫⁻ x in H ∩ X.menu t ⁻¹' {ψ}, f x ∂P := by
      apply setLIntegral_congr_fun ((hs.beforeMenu_le t _ hH).inter
        (hs.menuMeasurable t (measurableSet_singleton _)))
      intro x hx
      dsimp only
      rw [classLaw_singleton, show X.menu t x = row T i.1 from hx.2, valueAtHistory_past]
      change ENNReal.ofReal (logit β _ ((row T i.1).val.image (label T)) _) = _
      rw [row_image]
      rfl
    _ = _ := by
      rw [(hs.drawMenu t).setLIntegral_event (hs.beforeMenu_le t)
        (measurableSet_singleton ψ) hf hH]
      apply setLIntegral_congr_fun (hs.beforeMenu_le t _ hH)
      intro x _
      dsimp only
      rw [physicalMenuLaw_singleton, ENNReal.ofReal_mul (T.parameters.mass_pos i.1).le]
      exact congrArg (fun r => ENNReal.ofReal r * f x) (mass_row T i.1)

/-- This condition alone will suffice to reconstruct all sampling stages
of the canonical deterministic model. -/
def IncidenceLaw (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)
    (Y : ℕ → Ω → Arms T) (P : Measure Ω) : Prop :=
  (∀ t, Measurable (Y t)) ∧ ∀ t i H, MeasurableSet[historyInfo Y t] H →
    P (H ∩ Y t ⁻¹' {i}) =
    ∫⁻ x in H, ENNReal.ofReal (T.parameters.mass i.1 *
      logit β (pathValue (coded T Y) κ v₀ t x) i.1.val (label T i)) ∂P

end CQL.Embedding.Objective
