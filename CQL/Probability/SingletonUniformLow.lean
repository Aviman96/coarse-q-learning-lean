module

public import CQL.Dynamics.SingletonShiftContraction
public import CQL.Probability.SingletonHitSelection

/-! December D.12. The two thresholds are fixed by the unshifted
tree before specifying t, β, any prior, or any sampling process. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Metric Filter Set
open scoped Topology
universe w
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def UniformWinners (a : ↥(hittingFamily T) → Selector T.support) (t : ℝ)
    (β : Sensitivity) (p : ↥(hittingFamily T) → Valuation S) : Prop :=
  Function.Injective p ∧ (range p).ncard = (hittingFamily T).card ∧
  ∀ H, StableWinners (shift T (-t)) (a H) β (p H)

def UniformLow (h : Assumptions T) (a : ↥(hittingFamily T) → Selector T.support)
    (L B : ℝ) : Prop :=
  0 < L ∧ 0 < B ∧ (∀ H, HitSelector T h H.val (a H)) ∧
    ∀ t ≥ L, ∀ β : Sensitivity, B ≤ (β:ℝ)*t → ∃ p, UniformWinners T a t β p

/-- Distinction is witnessed on an actual competitive menu. Thus the
constant choice need not involve the distance between two fixed points. -/
theorem uniform_low (h : Assumptions T) : ∃ a L B, UniformLow T h a L B := by
  classical
  obtain ⟨a,ha,_⟩ := (hitting_equilibria T h).2
  choose L B r C η hL hB hr hC hη all using
    (fun H : ↥(hittingFamily T) => uniform_for_selector T h (ha H))
  obtain ⟨l,hl⟩ := (finite_range L).bddAbove
  obtain ⟨b,hb⟩ := (finite_range B).bddAbove
  refine ⟨a,max 1 l,max 1 b,zero_lt_one.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),ha,?_⟩
  intro t ht β hβ
  have large (H : ↥(hittingFamily T)) : L H ≤ t :=
    (hl (mem_range_self H)).trans ((le_max_right _ _).trans ht)
  have gain (H : ↥(hittingFamily T)) : B H ≤ (β:ℝ)*t :=
    (hb (mem_range_self H)).trans ((le_max_right _ _).trans hβ)
  have per (H : ↥(hittingFamily T)) : ∃ v, StableWinners (shift T (-t)) (a H) β v := by
    obtain ⟨v,_,hw,_⟩ := all H t (large H) β (gain H)
    exact ⟨v,hw⟩
  choose p hp using per
  have inj : Function.Injective p := by
    intro H K eq
    have sa : IsStrictSelector T.support (p H) (a H) := (hp H).2.1
    rw [eq] at sa
    exact Subtype.ext (distinct_strict_selectors T h (ha H) (ha K) sa (hp K).2.1)
  exact ⟨p,inj,by rw [ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_coe],hp⟩

theorem uniform_fixed_sensitivity (h : Assumptions T)
    {a : ↥(hittingFamily T) → Selector T.support} {L B : ℝ} (hu : UniformLow T h a L B)
    {β : Sensitivity} (positive : 0 < β) :
    ∀ᶠ z : ℝ in atBot, ∃ p, UniformWinners T a (-z) β p := by
  have pos : 0 < (β:ℝ) := positive
  filter_upwards [eventually_le_atBot (-max L (B/(β:ℝ)))] with z hz
  have bound : max L (B/(β:ℝ)) ≤ -z := le_neg.mp hz
  apply hu.2.2.2 _ ((le_max_left _ _).trans bound) β
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp ((le_max_right _ _).trans bound)

/-- At each fixed positive sensitivity one can moreover choose the
approximating points with vanishing absolute valuation error. -/
theorem uniform_selector_limit (h : Assumptions T) {H : Finset S} {a : Selector T.support}
    (ha : HitSelector T h H a) {β : Sensitivity} (positive : 0 < β) :
    ∃ p : ℝ → Valuation S, (∀ᶠ t : ℝ in atTop, StableWinners (shift T (-t)) a β (p t)) ∧
      Tendsto (fun t => ‖p t - selectorValues T a (-t)‖) atTop (𝓝 0) := by
  classical
  obtain ⟨L,B,r,C,η,_,_,_,_,hη,hall⟩ := uniform_for_selector T h ha
  have pos : 0 < (β:ℝ) := positive
  have ev : ∀ᶠ t : ℝ in atTop, ∃ v, StableWinners (shift T (-t)) a β v ∧
      ‖v - selectorValues T a (-t)‖ ≤ C*t*Real.exp (-(((β:ℝ)*t)*η)) := by
    filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (B/(β:ℝ))] with t hl hb
    have bound : B ≤ (β:ℝ)*t := by rw [mul_comm]; exact (div_le_iff₀ pos).mp hb
    obtain ⟨v,_,hv,_,herr⟩ := hall t hl β bound
    exact ⟨v,hv,herr⟩
  obtain ⟨p,hp⟩ := eventually_iff_exists_mem.mp ev
  let f (t : ℝ) := if ht : t ∈ p then (hp.2 t ht).choose else (0 : Valuation S)
  have good : ∀ᶠ t : ℝ in atTop, StableWinners (shift T (-t)) a β (f t) ∧
      ‖f t - selectorValues T a (-t)‖ ≤ C*t*Real.exp (-(((β:ℝ)*t)*η)) := by
    filter_upwards [hp.1] with t ht
    simpa only [f,dite_eq_left ht] using (hp.2 t ht).choose_spec
  refine ⟨f,good.mono (fun _ hg => hg.1),?_⟩
  have lg : Tendsto (fun t : ℝ => (β:ℝ)*t*η) atTop atTop :=
    (tendsto_id.const_mul_atTop pos).atTop_mul_const hη
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp lg).const_mul (C/((β:ℝ)*η))
  simp only [Function.comp_def,pow_one,mul_zero] at he
  have hlim : Tendsto (fun t : ℝ => C*t*Real.exp (-(((β:ℝ)*t)*η))) atTop (𝓝 0) := by
    apply he.congr
    intro t
    field_simp [pos.ne',hη.ne']
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (good.mono fun _ hg => hg.2) hlim

variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)

/-- Simultaneous capture on any physical realization of a tree in the
uniform range. No moment or prior parameter enters the two cutoffs. -/
theorem uniform_selection (U : ReducedTree D.ActiveClass) (h : Assumptions U)
    {a : ↥(hittingFamily U) → Selector U.support} {L B : ℝ} (hu : UniformLow U h a L B)
    {t : ℝ} (ht : L ≤ t) {β : Sensitivity} (hβ : B ≤ (β:ℝ)*t)
    (actual : D.reducedTree = shift U (-t)) :
    ∃ p, UniformWinners U a t β p ∧ ∀ H, ObjectiveModel.PositiveSelection.{w} D β (p H) := by
  obtain ⟨p,hp⟩ := hu.2.2.2 t ht β hβ
  refine ⟨p,hp,fun H => stable_selection D ?_⟩
  rw [actual]
  exact (hp.2.2 H).1

end CQL.HighSingleton
