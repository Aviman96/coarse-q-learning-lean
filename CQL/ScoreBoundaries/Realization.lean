module

public import CQL.ScoreBoundaries.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An actual probability law for the menu reweighting experiment

The experiment uses deterministic payoffs from the reduced tree. Separate
fresh coordinates implement the menu and the response to the realized menu.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.ScoreBoundaries
open OnlineWelfare ConflictingMenus ConflictingMenus.Label Cycling.Robust.Attainment.Sampling
open Randomizers

theorem cell_bound (w : Menu support) (s : Label) :
    |payoff0 Mixed.tree w.val s| ≤ 1 := by
  by_cases hs : s ∈ w.val
  · rw [Mixed.payoff_at w hs]
    unfold Mixed.row
    split <;> cases s <;> norm_num [Mixed.scores]
  · rw [payoff0_of_notMem _ _ hs, abs_zero]
    exact zero_le_one

theorem exists_process (β : Sensitivity) (κ : Prior Label) (v : Valuation Label) :
    ∃ X : Process Mixed.tree experiment, Reweights X β κ v := by
  obtain ⟨D⟩ := randomizers β κ v
  let F := filtration
  let cell (z : Menu support × Label) := payoff0 Mixed.tree z.1.val z.2
  let r (k : ℕ) (x : Streams) := cell (D.menu k x, D.selected k x)
  let score (k : ℕ) (x : Streams) := evaluate κ v (D.past k x)
  let profile (k : ℕ) (x : Streams) := logitProfile support β (score k x)
  have hm (k : ℕ) : @Measurable _ _ (F (k+1)) ⊤ (D.menu k) :=
    (D.menu_known k).mono (priorInfo_mono (show 4*k+1 ≤ 4*(k+1) by omega)) le_rfl
  have hc (k : ℕ) : @Measurable _ _ (F (k+1)) ⊤ (D.selected k) :=
    (D.timing k).2.mono (priorInfo_mono (show 4*k+2 ≤ 4*(k+1) by omega)) le_rfl
  have hr (k : ℕ) : Measurable[F (k+1)] (r k) :=
    (measurable_from_top (f := cell)).comp (pair_known (hm k) (hc k))
  have hrp (k : ℕ) : MemLp (r k) 2 experiment := by
    apply MemLp.of_bound ((hr k).mono (F.le _) le_rfl).aestronglyMeasurable 1
    exact .of_forall fun x => (Real.norm_eq_abs _).trans_le (cell_bound _ _)
  have hmenu (k : ℕ) (w : Menu support) :
      experiment[atom (D.menu k) w | F k] =ᵐ[experiment] fun _ => Mixed.tree.parameters.mass w :=
    (D.hm k).given le_rfl (fun _ => ()) measurable_const w
  have hchoice (k : ℕ) (s : Label) :
      experiment[atom (D.selected k) s | afterDraw (F k) (D.menu k)] =ᵐ[experiment]
        fun x => (profile k x).val (D.menu k x) s := by
    have hl : afterDraw (F k) (D.menu k) ≤ priorInfo Unit (4*k+1) :=
      sup_le (priorInfo_mono (Nat.le_succ (4*k))) (D.menu_known k).comap_le
    have hz : @Measurable _ _ (afterDraw (F k) (D.menu k)) ⊤ (D.state k) :=
      pair_known ((D.timing k).1.mono le_sup_left le_rfl) (Measurable.of_comap_le le_sup_right)
    rw [D.selected_eq k]
    exact (D.hc k).given hl (D.state k) hz s
  have hmean (k : ℕ) :
      experiment[r k | afterDraw (afterDraw (F k) (D.menu k)) (D.selected k)] =ᵐ[experiment]
        fun x => payoff0 Mixed.tree (D.menu k x).val (D.selected k x) := by
    let G := afterDraw (afterDraw (F k) (D.menu k)) (D.selected k)
    let _ : MeasurableSpace Streams := MeasurableSpace.pi
    have hG : G ≤ (inferInstance : MeasurableSpace Streams) :=
      sup_le (sup_le (F.le k) ((hm k).comap_le.trans (F.le _))) ((hc k).comap_le.trans (F.le _))
    have h₁ : @Measurable _ _ G ⊤ (D.menu k) :=
      Measurable.of_comap_le (le_sup_right.trans le_sup_left)
    have h₂ : @Measurable _ _ G ⊤ (D.selected k) := Measurable.of_comap_le le_sup_right
    have hg : Measurable[G] (r k) :=
      (measurable_from_top (f := cell)).comp (pair_known h₁ h₂)
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG hg.stronglyMeasurable
      ((hrp k).integrable one_le_two))
  have hsecond (k : ℕ) :
      experiment[(r k)^2 | F k] ≤ᵐ[experiment] fun _ => (1:ℝ) := by
    rw [← condExp_const (μ := experiment) (F.le k) (1 : ℝ)]
    refine condExp_mono (hrp k).integrable_sq (integrable_const _) (.of_forall fun x => ?_)
    change (r k x)^2 ≤ 1
    have hh : |r k x| ≤ 1 := cell_bound _ _
    nlinarith [sq_abs (r k x),abs_nonneg (r k x)]
  let X : Process Mixed.tree experiment :=
    { H := F, menu := D.menu, choice := D.selected, reward := r, score := score, profile := profile
      scoreKnown := fun k s => (measurable_from_top
        (f := fun a : Record k => evaluate κ v a s)).comp (D.timing k).1
      profileKnown := fun k w s => (measurable_from_top
        (f := fun a : Record k => (logitProfile support β (evaluate κ v a)).val w s)).comp
          (D.timing k).1
      menuNext := hm, choiceNext := hc, rewardNext := hr
      menuLaw := hmenu, choiceLaw := hchoice, rewardMean := hmean, memLp := hrp
      secondBound := 1, second := hsecond }
  refine ⟨X,.of_forall (fun _ _ => rfl),.of_forall (fun _ _ => rfl),.of_forall ?_⟩
  intro x k
  change evaluate κ v (D.past k x) = estimate κ v
    (fun j => D.menu j x) (fun j => D.selected j x) (fun j => r j x) k
  unfold evaluate
  apply estimate_past
  · intro j hj
    simp [extendRecord,hj,past]
  · intro j hj
    simp [extendRecord,hj,past]
  · intro j hj
    simp [extendRecord,hj,past,r,cell]

end CQL.ScoreBoundaries
