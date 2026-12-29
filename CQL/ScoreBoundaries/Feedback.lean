module

public import CQL.ScoreBoundaries.Randomize
public import CQL.ScoreBoundaries.Choice

/-!
# Adapting the learner to the product of uniform experiments

Every possible history is finite. Computing both within-menu means needs
no information about the present menu or choice.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set unitInterval
namespace CQL.ScoreBoundaries
open OnlineWelfare ConflictingMenus ConflictingMenus.Label Cycling.Robust.Attainment.Sampling

theorem pair_known {E Y : Type} [Finite E] [Finite Y] {F : MeasurableSpace Streams}
    {f : Streams → E} {g : Streams → Y}
    (hf : @Measurable _ _ F ⊤ f) (hg : @Measurable _ _ F ⊤ g) :
    @Measurable _ _ F ⊤ (fun x => (f x,g x)) := by
  refine @measurable_to_countable' (E × Y) Streams ⊤ inferInstance F (fun x => (f x,g x)) ?_
  rintro ⟨e,y⟩
  have he : (fun x => (f x,g x)) ⁻¹' {(e,y)} = (f ⁻¹' {e}) ∩ (g ⁻¹' {y}) := by
    ext x; simp
  rw [he]
  exact (hf (t := {e}) trivial).inter (hg (t := {y}) trivial)

abbrev Record (k : ℕ) := Fin k → Menu support × Label

def extendRecord {k : ℕ} (a : Record k) (j : ℕ) : Menu support × Label :=
  if h : j < k then a ⟨j,h⟩ else (menuAC,A)

def evaluate (κ : Prior Label) (v : Valuation Label) {k : ℕ} (a : Record k) : Valuation Label :=
  estimate κ v (fun j => (extendRecord a j).1) (fun j => (extendRecord a j).2)
    (fun j => payoff0 Mixed.tree (extendRecord a j).1.val (extendRecord a j).2) k

def chances (β : Sensitivity) (κ : Prior Label) (v : Valuation Label) (k : ℕ)
    (z : Record k × Menu support) : Label → ℝ :=
  (logitProfile support β (evaluate κ v z.1)).val z.2

structure Randomizers (β : Sensitivity) (κ : Prior Label) (v : Valuation Label) where
  m : ℕ → Unit → I → Menu support
  c : (k : ℕ) → Record k × Menu support → I → Label
  hm : ∀ k, Realizes (k,.inl 0) (fun _ => Mixed.tree.parameters.mass) (m k)
  hc : ∀ k, Realizes (k,.inl 1) (chances β κ v k) (c k)

theorem randomizers (β : Sensitivity) (κ : Prior Label) (v : Valuation Label) :
    Nonempty (Randomizers β κ v) := by
  let : Nonempty (Menu support) := ⟨menuAC⟩
  let : Nonempty Label := ⟨A⟩
  choose m hm using fun k => finite_draw (k,.inl 0)
    (fun _ : Unit => Mixed.tree.parameters.mass)
    (fun _ w => (Mixed.tree.parameters.mass_pos w).le)
    (fun _ => Mixed.tree.parameters.sum_mass)
  choose c hc using fun k => finite_draw (k,.inl 1) (chances β κ v k)
    (fun z s => logit_nonneg β (evaluate κ v z.1) z.2.val s)
    (fun z => sum_logit_univ β (evaluate κ v z.1) (support.menu_ne _ z.2.property))
  exact ⟨⟨m,c,hm,hc⟩⟩

namespace Randomizers

variable {β : Sensitivity} {κ : Prior Label} {v : Valuation Label}
  (D : Randomizers β κ v)

def menu (k : ℕ) (x : Streams) : Menu support :=
  D.m k () (x (k,.inl 0))

def selected (k : ℕ) (x : Streams) : Label :=
  D.c k ((fun j : Fin k => (D.menu j.val x, selected j.val x)),D.menu k x) (x (k,.inl 1))
termination_by k

def past (k : ℕ) (x : Streams) : Record k :=
  fun j => (D.menu j.val x, D.selected j.val x)

def state (k : ℕ) (x : Streams) : Record k × Menu support := (D.past k x,D.menu k x)

theorem selected_eq (k : ℕ) :
    D.selected k = fun x => D.c k (D.state k x) (x (k,.inl 1)) := by
  funext x
  rw [selected]
  rfl

theorem menu_known (k : ℕ) :
    @Measurable _ _ (priorInfo Unit (4*k+1)) ⊤ (D.menu k) :=
  (D.hm k).later (Nat.lt_succ_self (4*k+0)) (fun _ => ()) measurable_const

theorem timing (k : ℕ) :
    @Measurable _ _ (priorInfo Unit (4*k)) ⊤ (D.past k) ∧
    @Measurable _ _ (priorInfo Unit (4*k+2)) ⊤ (D.selected k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp : @Measurable _ _ (priorInfo Unit (4*k)) ⊤ (D.past k) := by
      refine @measurable_to_countable' (Record k) Streams ⊤ inferInstance (priorInfo Unit (4*k)) (D.past k) ?_
      intro a
      have he : D.past k ⁻¹' {a} =
          ⋂ j : Fin k, (fun x => (D.menu j.val x,D.selected j.val x)) ⁻¹' {a j} := by
        ext x
        simp only [mem_preimage,mem_singleton_iff,mem_iInter]
        exact funext_iff
      rw [he]
      refine MeasurableSet.iInter fun j => ?_
      have hm := (D.menu_known j.val).mono
        (priorInfo_mono (show 4*j.val+1 ≤ 4*k by omega)) le_rfl
      have hc := (ih j.val j.isLt).2.mono
        (priorInfo_mono (show 4*j.val+2 ≤ 4*k by omega)) le_rfl
      exact pair_known hm hc (t := {a j}) trivial
    refine ⟨hp,?_⟩
    rw [D.selected_eq k]
    apply (D.hc k).later (Nat.lt_succ_self (4*k+1))
    exact pair_known (hp.mono (priorInfo_mono (by omega)) le_rfl)
      ((D.menu_known k).mono (priorInfo_mono (by omega)) le_rfl)

def filtration : Filtration ℕ (inferInstance : MeasurableSpace Streams) :=
  ⟨fun k => priorInfo Unit (4*k), fun _ _ h => priorInfo_mono (Nat.mul_le_mul_left _ h),
    fun _ => priorInfo_le _⟩

end Randomizers
end CQL.ScoreBoundaries
