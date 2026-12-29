module

public import CQL.ScoreCompletion.Oracle
public import CQL.ScoreBoundaries.Feedback
import Mathlib.Tactic.NormNum

/-!
# An online law at touching endpoints

December 24, lines 6524–6535 and 6595–6604. Pre-menu information consists of
the earlier coordinates of the product space. One fresh uniform selects
the menu and another selects the class with the menu's logit probabilities.
The two remaining coordinates of each date are unused.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace CQL.ScoreCompletion
open ConflictingMenus ConflictingMenus.Label ScoreBoundaries OnlineWelfare
open Cycling.Robust.Attainment.Sampling

def policy (k : ℕ) : ChoiceProfile support :=
  logitProfile support ((k : Sensitivity)^2) (schedule k)

theorem initial :
    schedule 0 = 0 ∧ ((0 : ℕ) : Sensitivity)^2 = 0 ∧
    policy 0 = logitProfile support 0 0 := by
  have h : schedule 0 = 0 := by
    funext s
    cases s <;> simp [schedule]
  exact ⟨h, by norm_num, by simp [policy, h]⟩

theorem bounded_payoffs (w : Menu support) (s : Label) : |payoff0 boundary w.val s| ≤ 1 := by
  by_cases hs : s ∈ w.val
  · rw [entry w hs, row]
    split <;> cases s <;> norm_num [heights]
  · rw [payoff0_of_notMem _ _ hs, abs_zero]
    exact zero_le_one

/-- A deterministic plan on the boundary tree, implemented using genuine draws. -/
theorem scheduled_process :
    ∃ X : Process boundary experiment, X.H = Randomizers.filtration ∧
      X.secondBound = 1 ∧ X.DeterministicRewards ∧
      ∀ k x, X.score k x = schedule k ∧ X.profile k x = policy k := by
  let : Nonempty (Menu support) := ⟨menuAC⟩
  let : Nonempty Label := ⟨A⟩
  choose drawMenu hmenu using fun k => finite_draw (k,.inl 0)
    (fun _ : Unit => boundary.parameters.mass)
    (fun _ w => (boundary.parameters.mass_pos w).le)
    (fun _ => boundary.parameters.sum_mass)
  choose drawClass hclass using fun k => finite_draw (k,.inl 1) (policy k).val
    (policy k).nonneg
    (fun w => sum_logit_univ _ _ (support.menu_ne _ w.property))
  let F := Randomizers.filtration
  let m (k : ℕ) (x : Streams) := drawMenu k () (x (k,.inl 0))
  let s (k : ℕ) (x : Streams) := drawClass k (m k x) (x (k,.inl 1))
  let cell (z : Menu support × Label) := payoff0 boundary z.1.val z.2
  let r (k : ℕ) (x : Streams) := cell (m k x, s k x)
  have revealed (k : ℕ) : @Measurable _ _ (priorInfo Unit (4*k+1)) ⊤ (m k) :=
    (hmenu k).later (Nat.lt_succ_self (4*k+0)) (fun _ => ()) measurable_const
  have hm (k : ℕ) : @Measurable _ _ (F (k+1)) ⊤ (m k) :=
    (revealed k).mono (priorInfo_mono (show 4*k+1 ≤ 4*(k+1) by omega)) le_rfl
  have hs (k : ℕ) : @Measurable _ _ (F (k+1)) ⊤ (s k) :=
    (hclass k).later (show 4*k+1 < 4*(k+1) by omega) (m k) (hm k)
  have hr (k : ℕ) : Measurable[F (k+1)] (r k) :=
    (measurable_from_top (f := cell)).comp (pair_known (hm k) (hs k))
  have hl (k : ℕ) : MemLp (r k) 2 experiment :=
    MemLp.of_bound ((hr k).mono (F.le _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (bounded_payoffs _ _))
  have menuLaw (k : ℕ) (w : Menu support) :
      experiment[atom (m k) w | F k] =ᵐ[experiment] fun _ => boundary.parameters.mass w :=
    (hmenu k).given le_rfl (fun _ => ()) measurable_const w
  have choiceLaw (k : ℕ) (i : Label) :
      experiment[atom (s k) i | afterDraw (F k) (m k)] =ᵐ[experiment]
        fun x => (policy k).val (m k x) i :=
    (hclass k).given (sup_le (priorInfo_mono (Nat.le_succ (4*k))) (revealed k).comap_le)
      (m k) (Measurable.of_comap_le le_sup_right) i
  have rewardMean (k : ℕ) :
      experiment[r k | afterDraw (afterDraw (F k) (m k)) (s k)] =ᵐ[experiment] r k := by
    let G := afterDraw (afterDraw (F k) (m k)) (s k)
    let _ : MeasurableSpace Streams := MeasurableSpace.pi
    have hg : G ≤ (inferInstance : MeasurableSpace Streams) :=
      sup_le (sup_le (F.le k) ((hm k).comap_le.trans (F.le _))) ((hs k).comap_le.trans (F.le _))
    have hg₁ : @Measurable _ _ G ⊤ (m k) :=
      Measurable.of_comap_le (le_sup_right.trans le_sup_left)
    have hg₂ : @Measurable _ _ G ⊤ (s k) := Measurable.of_comap_le le_sup_right
    have h : Measurable[G] (r k) :=
      (measurable_from_top (f := cell)).comp (pair_known hg₁ hg₂)
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hg h.stronglyMeasurable
      ((hl k).integrable one_le_two))
  have second (k : ℕ) : experiment[(r k)^2 | F k] ≤ᵐ[experiment] fun _ => (1:ℝ) := by
    rw [← condExp_const (μ := experiment) (F.le k) (1 : ℝ)]
    exact condExp_mono (hl k).integrable_sq (integrable_const _) (.of_forall fun x =>
      (sq_le_one_iff_abs_le_one (r k x)).2 (bounded_payoffs _ _))
  let X : Process boundary experiment :=
    { H := F, menu := m, choice := s, reward := r
      score := fun k _ => schedule k, profile := fun k _ => policy k
      scoreKnown := fun _ _ => measurable_const, profileKnown := fun _ _ _ => measurable_const
      menuNext := hm, choiceNext := hs, rewardNext := hr
      menuLaw := menuLaw, choiceLaw := choiceLaw, rewardMean := rewardMean, memLp := hl
      secondBound := 1, second := second }
  exact ⟨X,rfl,rfl,.of_forall fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩⟩

end CQL.ScoreCompletion
