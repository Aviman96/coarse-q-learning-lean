module

public import CQL.Equilibrium.SingletonHitEquilibria
public import CQL.Math.CoordinateSeparation

/-! December D.9. Only the baseline singleton payoff coordinates vary.
All probabilities and all competitive payoffs remain fixed. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Replace rather than increment each baseline singleton payoff. -/
abbrev resetSingletons (x : S → ℝ) : ReducedTree S :=
  singletonShift T (fun i => x i - anchor T i)

theorem resetSingletons_payoff (x : S → ℝ) (ω : Menu T.support) (i : S) :
    payoff0 (resetSingletons T x) ω.val i =
      if ω.val = {i} then x i else payoff0 T ω.val i := by
  rw [payoff0_singletonShift]
  split_ifs with he
  · rw [he,anchor]
    ring
  · exact add_zero _

theorem resetSingletons_assumptions (h : Assumptions T) (x : S → ℝ) :
    Assumptions (resetSingletons T x) := ⟨h.two,h.connected,h.singleton⟩

def competitiveIntercept (a : Selector T.support) (i : S) : ℝ :=
  baseMean T (pureProfile a) i - singletonShare T (pureProfile a) i * anchor T i

theorem resetSingletons_mean (x : S → ℝ) (a : Selector T.support) (i : S) :
    baseMean (resetSingletons T x) (pureProfile a) i =
      competitiveIntercept T a i + singletonShare T (pureProfile a) i * x i := by
  unfold baseMean
  rw [profileRewardMass_singletonShift]
  unfold competitiveIntercept baseMean singletonShare
  change (_ + _ * (x i - anchor T i)) / selectionMass T (pureProfile a) i = _
  ring

def genericSingletonPayoffs : Set (S → ℝ) :=
  separatedCoordinates (competitiveIntercept T) (fun a => singletonShare T (pureProfile a))

theorem genericSingletonPayoffs_full (h : Assumptions T) :
    IsOpen (genericSingletonPayoffs T) ∧ Dense (genericSingletonPayoffs T) ∧
    ∀ᵐ x ∂volume, x ∈ genericSingletonPayoffs T := by
  apply separatedCoordinates_generic
  intro a i
  exact div_pos ((mass0_pos_iff T _).mpr (h.singleton i))
    (selection_pos_of_singletons T h.singleton (pureProfile a) i)

theorem generic_singleton_ranking {x : S → ℝ} (gen : x ∈ genericSingletonPayoffs T) :
    ∀ᶠ z : ℝ in atBot, ∀ a : Selector T.support,
      Function.Injective (selectorValues (resetSingletons T x) a z) := by
  apply eventually_all.mpr
  intro a
  change ∀ᶠ z : ℝ in atBot, ∀ ⦃i j⦄, selectorValues (resetSingletons T x) a z i =
    selectorValues (resetSingletons T x) a z j → i = j
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let b := baseMean (resetSingletons T x) (pureProfile a)
  let c := singletonShare T (pureProfile a)
  by_cases ne : i = j
  · exact .of_forall fun _ _ => ne
  by_cases same : c i = c j
  · have sep : b i ≠ b j := by
      unfold b
      rw [resetSingletons_mean,resetSingletons_mean]
      exact gen a i j ne same
    refine .of_forall fun z he => ?_
    change b i + c i*z = b j + c j*z at he
    rw [same] at he
    exact (sep (add_right_cancel he)).elim
  · filter_upwards [eventually_lt_atBot ((b j - b i)/(c i - c j))] with z hz
    intro he
    change b i + c i*z = b j + c j*z at he
    exact (hz.ne ((eq_div_iff (sub_ne_zero.mpr same)).mpr (by linarith only [he]))).elim

/-- Selectors are chosen once for the fixed menu law. One common tail
orders all valuations for all selectors at every generic baseline. -/
theorem generic_hitting_equilibria (h : Assumptions T) :
    ∃ a : ↥(hittingFamily T) → Selector T.support,
      (∀ H, HitSelector T h H.val (a H)) ∧
      ∀ x ∈ genericSingletonPayoffs T, ∀ᶠ z : ℝ in atBot,
      ∀ H, Function.Injective (selectorValues (resetSingletons T x) (a H) z) ∧
        IsStrictVE (shift (resetSingletons T x) z) (selectorValues (resetSingletons T x) (a H) z) := by
  obtain ⟨a,ha,_⟩ := (hitting_equilibria T h).2
  refine ⟨a,ha,?_⟩
  intro x gen
  let U := resetSingletons T x
  let hu := resetSingletons_assumptions T h x
  filter_upwards [eventually_lt_atBot (-payoffRange U / hittingGap U hu),
    generic_singleton_ranking T gen] with z hz inj
  intro H
  have ha' : HitSelector U hu H.val (a H) := by
    obtain ⟨wins,inside,outside,within,across⟩ := ha H
    exact ⟨wins,inside,outside,within,across⟩
  obtain ⟨sel,ve,_⟩ := hit_selector_ve U hu ha' hz
  exact ⟨inj _,a H,sel,ve,(inj _).injOn⟩

end CQL.HighSingleton
