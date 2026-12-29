module

public import CQL.Probability.ObservedKernels
public import Mathlib.Probability.Process.Filtration

/-!
# Information before and within a period

Appendix A, lines 217–227 (physical PDF page 49). The objective filtration
records the hidden alternatives chosen before the current period. The
observed filtration contains only Alice's observed triples.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace CQL.Probability

variable {Ω E A S : Type*} [MeasurableSpace E]

theorem measurable_past [MeasurableSpace Ω] {Y : ℕ → Ω → E} (hY : ∀ j, Measurable (Y j)) (k : ℕ) :
    Measurable (past Y k) := measurable_pi_iff.mpr fun j => hY j.val

theorem historyInfo_eval (Y : ℕ → Ω → E) {j k : ℕ} (hjk : j < k) :
    Measurable[historyInfo Y k] (Y j) :=
  (measurable_pi_apply (X := fun _ : Fin k => E) ⟨j,hjk⟩).comp (comap_measurable (past Y k))

theorem historyInfo_mono (Y : ℕ → Ω → E) : Monotone (historyInfo Y) := by
  intro j k hjk
  let : MeasurableSpace Ω := historyInfo Y k
  apply Measurable.comap_le
  exact measurable_pi_iff.mpr (fun t : Fin j => historyInfo_eval Y (t.isLt.trans_le hjk))

variable [Fintype A] [DecidableEq A] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S)

theorem observedInfo_le_beforeMenu (k : ℕ) : historyInfo (observed D X) k ≤ beforeMenu X k := by
  let : MeasurableSpace Ω := beforeMenu X k
  apply Measurable.comap_le
  exact measurable_pi_iff.mpr (fun t : Fin k => (measurable_observe D).comp
    (historyInfo_eval (physical X) t.isLt))

section
omit [Fintype A] [DecidableEq S]

theorem beforeMenu_le_beforeReward (k : ℕ) : beforeMenu X k ≤ beforeReward X k :=
  le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem menuKnown (k : ℕ) : Measurable[afterMenu X k] (X.menu k) :=
  (comap_measurable (X.menu k)).mono le_sup_right le_rfl

theorem classKnown (k : ℕ) : Measurable[afterClass X k] (X.choice k) :=
  (comap_measurable (X.choice k)).mono le_sup_right le_rfl

theorem armKnown (k : ℕ) : Measurable[beforeReward X k] (X.arm k) :=
  (comap_measurable (X.arm k)).mono le_sup_right le_rfl

theorem rewardKnownNext (k : ℕ) : Measurable[beforeMenu X (k+1)] (reward X k) :=
  (historyInfo_eval (physical X) (Nat.lt_succ_self k)).snd.snd.snd

theorem beforeReward_le_beforeMenu_succ (k : ℕ) : beforeReward X k ≤ beforeMenu X (k+1) := by
  have hf := historyInfo_eval (physical X) (Nat.lt_succ_self k)
  exact sup_le (sup_le (sup_le (historyInfo_mono (physical X) (Nat.le_succ _))
    hf.fst.comap_le) hf.snd.fst.comap_le) hf.snd.snd.fst.comap_le

end

variable [Fintype S] [mΩ : MeasurableSpace Ω] {R : RewardLaws A} {P : Measure Ω}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}
variable {D X}

theorem ObjectiveSampling.rewardMeasurable (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    Measurable (reward X k) := by
  let := h.armDiscrete
  exact (measurable_from_prod_countable_left (f := fun p : Ω × A => X.potential k p.2 p.1)
    (h.potentialMeasurable k)).comp (measurable_id.prodMk (h.armMeasurable k))

theorem ObjectiveSampling.physicalMeasurable (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    Measurable (physical X k) :=
  (h.menuMeasurable k).prodMk ((h.classMeasurable k).prodMk ((h.armMeasurable k).prodMk (h.rewardMeasurable k)))

theorem ObjectiveSampling.observedMeasurable (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    Measurable (observed D X k) := (measurable_observe D).comp (h.physicalMeasurable k)

theorem ObjectiveSampling.beforeMenu_le (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    beforeMenu X k ≤ mΩ := (measurable_past h.physicalMeasurable k).comap_le

theorem ObjectiveSampling.beforeReward_le (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    beforeReward X k ≤ mΩ := (beforeReward_le_beforeMenu_succ X k).trans (h.beforeMenu_le (k+1))

/-- Objective pre-menu histories supply the filtration for the visit-count martingale. -/
def ObjectiveSampling.filtration (h : ObjectiveSampling D R X P β κ v₀) : Filtration ℕ mΩ where
  seq := beforeMenu X
  mono' := historyInfo_mono (physical X)
  le' := h.beforeMenu_le

end CQL.Probability
