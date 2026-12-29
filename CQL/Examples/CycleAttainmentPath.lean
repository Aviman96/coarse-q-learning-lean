module

public import CQL.Examples.CycleAttainmentKernels

/-!
# Constructing the actual harmonic process

December 24, lines 149–205 and 1917–1932. Each recursive evaluation
of the logit uses the realized observed history. Each of the four
information sets within a date depends only on coordinates drawn
strictly before the next randomization.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function unitInterval

namespace CQL.Cycling.Robust.Attainment.Sampling.Responses
open Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S]
  {D : ObjectiveModel A S} {R : RewardLaws A} {β : Sensitivity}
  (r : Responses D R β) (κ : Prior S) (v₀ : Valuation S)

def chosen (k : ℕ) (x : Space A) : S :=
  let v := valueAtHistory κ v₀ (fun j : Fin k =>
    let p := r.menu (x (j.val,.inl 0))
    let s := chosen j.val x
    let a := r.arm (p,s) (x (j.val,.inl 2))
    (p.val.image D.classOf,s,r.potential a (x (j.val,.inr a))))
  r.choice (v,r.menu (x (k,.inl 0))) (x (k,.inl 1))
termination_by k

def draws : Draws (Space A) A S where
  menu k x := r.menu (x (k,.inl 0))
  choice := r.chosen κ v₀
  arm k x := r.arm (r.menu (x (k,.inl 0)),r.chosen κ v₀ k x) (x (k,.inl 2))
  potential k a x := r.potential a (x (k,.inr a))

def input (k : ℕ) (x : Space A) : Valuation S × PhysicalMenu A :=
  (valueAtHistory κ v₀ (past (observed D (r.draws κ v₀)) k x),(r.draws κ v₀).menu k x)

theorem choice_eq (k : ℕ) :
    (r.draws κ v₀).choice k = fun x => r.choice (r.input κ v₀ k x) (x (k,.inl 1)) := by
  funext x
  change r.chosen κ v₀ k x = _
  rw [chosen]
  rfl

theorem available (k : ℕ) (x : Space A) :
    (r.draws κ v₀).choice k x ∈ ((r.draws κ v₀).menu k x).val.image D.classOf := by
  rw [r.choice_eq κ v₀ k]
  exact r.choice_mem (r.input κ v₀ k x) _

variable [MeasurableSingletonClass S]

theorem input_meas (k : ℕ) :
    Measurable[afterMenu (r.draws κ v₀) k] (r.input κ v₀ k) := by
  let X := r.draws κ v₀
  have hv := (measurable_valueAtHistory κ v₀ k).comp (comap_measurable (past (observed D X) k))
  exact (hv.mono ((observedInfo_le_beforeMenu D X k).trans le_sup_left) le_rfl).prodMk
    (menuKnown X k)

variable [MeasurableSingletonClass A]

theorem timing (k : ℕ) :
    let X := r.draws κ v₀
    beforeMenu X k ≤ priorInfo A (4*k) ∧
    afterMenu X k ≤ priorInfo A (4*k+1) ∧
    afterClass X k ≤ priorInfo A (4*k+2) ∧
    beforeReward X k ≤ priorInfo A (4*k+3) ∧
    Measurable[priorInfo A (4*k+4)] (physical X k) := by
  let X := r.draws κ v₀
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hb : beforeMenu X k ≤ priorInfo A (4*k) := by
      let := priorInfo A (4*k)
      apply Measurable.comap_le
      exact measurable_pi_iff.mpr fun j =>
        (ih j.val j.isLt).2.2.2.2.mono (priorInfo_mono (by omega)) le_rfl
    have hm : Measurable[priorInfo A (4*k+1)] (X.menu k) :=
      r.menu_meas.comp (earlier (i := (k,.inl 0)) (Nat.lt_succ_self (4*k+0)))
    have h₁ : afterMenu X k ≤ priorInfo A (4*k+1) :=
      sup_le (hb.trans (priorInfo_mono (by omega))) hm.comap_le
    have hc : Measurable[priorInfo A (4*k+2)] (X.choice k) := by
      rw [show X = r.draws κ v₀ from rfl, r.choice_eq]
      exact r.choice_meas.comp (((r.input_meas κ v₀ k).mono
        (h₁.trans (priorInfo_mono (by omega))) le_rfl).prodMk
          (earlier (i := (k,.inl 1)) (Nat.lt_succ_self (4*k+1))))
    have h₂ : afterClass X k ≤ priorInfo A (4*k+2) :=
      sup_le (h₁.trans (priorInfo_mono (by omega))) hc.comap_le
    have ha : Measurable[priorInfo A (4*k+3)] (X.arm k) :=
      r.arm_meas.comp (((hm.mono (priorInfo_mono (by omega)) le_rfl).prodMk
        (hc.mono (priorInfo_mono (by omega)) le_rfl)).prodMk
        (earlier (i := (k,.inl 2)) (Nat.lt_succ_self (4*k+2))))
    have h₃ : beforeReward X k ≤ priorInfo A (4*k+3) :=
      sup_le (h₂.trans (priorInfo_mono (by omega))) ha.comap_le
    refine ⟨hb,h₁,h₂,h₃,?_⟩
    have hm' := hm.mono (priorInfo_mono (show 4*k+1 ≤ 4*k+4 by omega)) le_rfl
    have hc' := hc.mono (priorInfo_mono (show 4*k+2 ≤ 4*k+4 by omega)) le_rfl
    have ha' := ha.mono (priorInfo_mono (show 4*k+3 ≤ 4*k+4 by omega)) le_rfl
    have hp (a : A) : Measurable[priorInfo A (4*k+4)] (X.potential k a) :=
      (r.potential_meas a).comp (earlier (i := (k,.inr a)) (Nat.lt_succ_self (4*k+3)))
    have hr : Measurable[priorInfo A (4*k+4)] (reward X k) := by
      let := priorInfo A (4*k+4)
      exact (measurable_from_prod_countable_left
        (f := fun p : Space A × A => X.potential k p.2 p.1) hp).comp (measurable_id.prodMk ha')
    exact hm'.prodMk (hc'.prodMk (ha'.prodMk hr))

end CQL.Cycling.Robust.Attainment.Sampling.Responses
