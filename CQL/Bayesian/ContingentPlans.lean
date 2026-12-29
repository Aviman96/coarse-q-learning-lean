module

public import CQL.Bayesian.BerkNash
public import CQL.Bayesian.SignalLaw
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Known bonuses and full contingent plans

Separability is proved for every class model. At a minimizing model
the unperturbed recommendation already maximizes its row. One mistake
then costs at least the announced bonus times the mass of that row.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
variable {T : ReducedTree S} (D : Model T Y)
variable {α : Law (Selector T.support)} {σ : ChoiceProfile T.support}

def bonus (τ : ℝ) (φ : Selector T.support) (ω : Menu T.support) (s : S) : ℝ :=
  if s = (φ ω).val then τ else 0

theorem bonus_values (τ : ℝ) (φ : Selector T.support) (ω : Menu T.support) (s : S) :
    bonus τ φ ω s ∈ ({0,τ} : Set ℝ) := by
  unfold bonus
  split <;> simp

theorem base_reward (τ : ℝ) (φ : Selector T.support) (ω : Menu T.support) (s : S)
    (y : Y) : (D.reward y + bonus τ φ ω s) - bonus τ φ ω s = D.reward y :=
  add_sub_cancel_right _ _

def payoff (q : S → Law Y) (τ : ℝ) (φ : Selector T.support) (ω : Menu T.support) (s : S) :=
  D.beliefsValue q s + bonus τ φ ω s

def augmentedUtility (α : Law (Selector T.support)) (q : S → Law Y) (τ : ℝ)
    (F : Contingent α) : ℝ :=
  ∑ i : α.Live × Menu T.support × Y,
    (D.reward i.2.2 + bonus τ i.1.val i.2.1 (F i.1 i.2.1).val) * (D.proposedLaw α F q).mass i

theorem augmented_formula (α : Law (Selector T.support)) (q : S → Law Y) (τ : ℝ)
    (F : Contingent α) :
    D.augmentedUtility α q τ F = ∑ z : α.Live, ∑ ω,
      α.mass z.val * D.subjective.val ω * D.payoff q τ z.val ω (F z ω).val := by
  simp only [augmentedUtility, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ω _ => ?_
  let s := (F z ω).val
  let c := α.mass z.val * D.subjective.val ω
  let b := bonus τ z.val ω s
  calc
    _ = c * (∑ y, D.reward y * (q s).mass y) + c * b * ∑ y, (q s).mass y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      change (D.reward y + b) * (α.mass z.val * (D.subjective.val ω * (q s).mass y)) = _
      unfold c
      ring
    _ = _ := by
      rw [Law.total]
      unfold payoff beliefsValue
      dsimp only [s, c, b]
      ring

theorem separable (α : Law (Selector T.support)) (q : S → Law Y) (τ : ℝ)
    (F : Contingent α) :
    (∀ G, D.augmentedUtility α q τ G ≤ D.augmentedUtility α q τ F) ↔
      ∀ (z : α.Live) (ω : Menu T.support) s, s ∈ ω.val →
        D.payoff q τ z.val ω s ≤ D.payoff q τ z.val ω (F z ω).val := by
  constructor
  · intro h z ω s hs
    by_contra! hlt
    have hex (i : α.Live) (m : Menu T.support) :=
      Finset.exists_max_image m.val (D.payoff q τ i.val m) (T.support.menu_ne _ m.property)
    let G : Contingent α := fun i m => ⟨(hex i m).choose, (hex i m).choose_spec.1⟩
    have hg (i : α.Live) (m : Menu T.support) (r : S) (hr : r ∈ m.val) :
        D.payoff q τ i.val m r ≤ D.payoff q τ i.val m (G i m).val :=
      (hex i m).choose_spec.2 r hr
    have hw (i : α.Live) (m : Menu T.support) : 0 < α.mass i.val * D.subjective.val m :=
      mul_pos i.property (D.subjective.property.1 m)
    have hl (i : α.Live) (m : Menu T.support) := mul_le_mul_of_nonneg_left
      (hg i m _ (F i m).property) (hw i m).le
    have hh := h G
    rw [augmented_formula, augmented_formula] at hh
    exact hh.not_gt (Finset.sum_lt_sum
      (fun i _ => Finset.sum_le_sum fun m _ => hl i m)
      ⟨z, Finset.mem_univ _, Finset.sum_lt_sum (fun m _ => hl z m)
        ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (hlt.trans_le (hg z ω s hs)) (hw z ω)⟩⟩)
  · intro h G
    rw [augmented_formula, augmented_formula]
    exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (h z ω _ (G z ω).property)
        (mul_pos z.property (D.subjective.property.1 ω)).le

theorem bonus_gap (h : Marginals α σ) (hv : IsVE T (D.value σ) σ)
    (τ : ℝ) (z : α.Live) (ω : Menu T.support)
    (s : S) (hs : s ∈ ω.val) (hne : s ≠ (z.val ω).val) :
    τ ≤ D.payoff (D.pool σ) τ z.val ω (z.val ω).val - D.payoff (D.pool σ) τ z.val ω s := by
  have hr := ((h.greedy_iff _).mp hv.1 z.val z.property ω).2 s hs
  unfold value at hr
  simp only [payoff, bonus, ite_true, ite_eq_right hne, add_zero]
  linarith

theorem contingent_gap (h : Marginals α σ) (hv : IsVE T (D.value σ) σ)
    (τ : ℝ) (hτ : 0 < τ) (F : Contingent α) (hne : F ≠ follow α) :
    ∃ (z : α.Live) (ω : Menu T.support), (F z ω).val ≠ (z.val ω).val ∧
      0 < α.mass z.val * D.subjective.val ω * τ ∧
      α.mass z.val * D.subjective.val ω * τ ≤
        D.augmentedUtility α (D.pool σ) τ (follow α) -
          D.augmentedUtility α (D.pool σ) τ F := by
  obtain ⟨z,ω,hd⟩ : ∃ (z : α.Live) (ω : Menu T.support), (F z ω).val ≠ (z.val ω).val := by
    by_contra! h
    exact hne (funext fun z => funext fun ω => Subtype.ext (h z ω))
  have pos (i : α.Live) (m : Menu T.support) : 0 < α.mass i.val * D.subjective.val m :=
    mul_pos i.property (D.subjective.property.1 m)
  refine ⟨z,ω,hd,mul_pos (pos z ω) hτ,?_⟩
  let δ (i : α.Live) (m : Menu T.support) :=
    D.payoff (D.pool σ) τ i.val m (i.val m).val - D.payoff (D.pool σ) τ i.val m (F i m).val
  have hn (i : α.Live) (m : Menu T.support) : 0 ≤ δ i m := by
    by_cases he : (F i m).val = (i.val m).val
    · simp [δ, he]
    exact hτ.le.trans (D.bonus_gap h hv τ i m _ (F i m).property he)
  let c (i : α.Live) (m : Menu T.support) := α.mass i.val * D.subjective.val m * δ i m
  have hc (i : α.Live) (m : Menu T.support) : 0 ≤ c i m :=
    mul_nonneg (pos i m).le (hn i m)
  rw [augmented_formula, augmented_formula]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  change _ ≤ ∑ i, ∑ m, c i m
  refine le_trans (b := c z ω)
    (mul_le_mul_of_nonneg_left (D.bonus_gap h hv τ z ω _ (F z ω).property hd) (pos z ω).le) ?_
  exact (Finset.single_le_sum (f := c z) (fun m _ => hc z m) (Finset.mem_univ ω)).trans
    (Finset.single_le_sum (f := fun i => ∑ m, c i m)
      (fun i _ => Finset.sum_nonneg fun m _ => hc i m) (Finset.mem_univ z))

end CQL.Bayesian.Model
