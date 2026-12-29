module

public import CQL.LowPriority.Selector
public import CQL.Dynamics.SingletonGenericTables
public import CQL.Dynamics.SingletonPairs
public import CQL.Probability.SingletonUniformLow

/-! # Priority rules with and without payoff genericity -/

@[expose] public section
noncomputable section
namespace CQL.LowPriority
open HighSingleton Set Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem minimal_data (h : Assumptions T) :
    2 ≤ (hittingFamily T).card ∧
    (∀ H ∈ hittingFamily T, H.Nonempty ∧
      ∀ p ∈ H, ∃ m : Menu T.support, 2 ≤ m.val.card ∧ p ∈ m.val ∧
        ∀ i ∈ m.val, i ∈ H → i = p) ∧
    (Fintype.card S = 2 →
      (hittingFamily T).card = 2 ∧ ∀ H ∈ hittingFamily T, H.card = 1) :=
  ⟨two_le_hittingFamily T h,fun _ hm => ⟨hitting_nonempty T h hm,
    fun _ hi => exclusive_menu T ((mem_hittingFamily T).mp hm) hi⟩,two_class_sharp T h⟩

theorem priority (h : Assumptions T) :
    ∃ a : ↥(hittingFamily T) → Selector T.support,
      (∀ H, HitSelector T h H.val (a H)) ∧ ∀ z < -payoffRange T / hittingGap T h,
      Function.Injective (fun H => selectorValues T (a H) z) ∧
      ∀ H, competitiveWinners T (a H) = H.val ∧
        IsStrictSelector T.support (selectorValues T (a H) z) (a H) ∧
        IsVE (shift T z) (selectorValues T (a H) z) (pureProfile (a H)) ∧
        MenuWiseStrict T.support (selectorValues T (a H) z) ∧
        ∀ i ∈ H.val, ∀ j ∉ H.val, selectorValues T (a H) z j < selectorValues T (a H) z i := by
  obtain ⟨a,ha,hs⟩ := (hitting_equilibria T h).2
  exact ⟨a,ha,fun z hz => ⟨(hs z hz).1,fun H => ⟨(ha H).winners,(hs z hz).2 H⟩⟩⟩

theorem ordered_payoffs (h : Assumptions T) :
    ∃ G : Set (Incidence T.support → ℝ), IsOpen G ∧ Dense G ∧ (∀ᵐ π ∂volume, π ∈ G) ∧
      ∃ a : ↥(hittingFamily T) → Selector T.support,
        (∀ H, HitSelector T h H.val (a H)) ∧ ∀ π ∈ G, ∀ᶠ z : ℝ in atBot,
        ∀ H, Function.Injective (selectorValues (withPayoffs T π) (a H) z) ∧
          IsStrictVE (shift (withPayoffs T π) z) (selectorValues (withPayoffs T π) (a H) z) ∧
          ∀ i ∈ H.val, ∀ j ∉ H.val, selectorValues (withPayoffs T π) (a H) z j <
            selectorValues (withPayoffs T π) (a H) z i := by
  obtain ⟨ho,hd,hv⟩ := genericPayoffTables_full T h
  exact ⟨_,ho,hd,hv,generic_hitting_tables T h⟩

theorem paired {I : Type*} [Fintype I] (e : I × Bool ≃ S) (hp : PairedSupport T e)
    (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    Fintype.card S = 2 * Fintype.card I ∧ (hittingFamily T).card = 2 ^ Fintype.card I ∧
      ∀ᶠ β in atTop, ∃ E : Finset (Valuation S), E.card = 2 ^ Fintype.card I ∧
        ∀ v ∈ E, StableAt (shift T z) β v := by
  obtain ⟨he,hc⟩ := paired_hitting_count T e hp
  exact ⟨he,hc,paired_stable_count T e hp h hz⟩

theorem beta_first (h : Assumptions T) (β : Sensitivity) (hb : 0 < β) :
    ∃ a : ↥(hittingFamily T) → Selector T.support,
      (∀ H, HitSelector T h H.val (a H)) ∧ ∀ᶠ z : ℝ in atBot,
      ∃ p : ↥(hittingFamily T) → Valuation S, Function.Injective p ∧
        (range p).ncard = (hittingFamily T).card ∧
        ∀ H, StableWinners (shift T z) (a H) β (p H) := by
  obtain ⟨a,L,B,hu⟩ := uniform_low T h
  refine ⟨a,hu.2.2.1,?_⟩
  filter_upwards [uniform_fixed_sensitivity T h hu hb] with z hz
  obtain ⟨p,hp,hc,hw⟩ := hz
  refine ⟨p,hp,hc,?_⟩
  rw [← neg_neg z]
  exact hw

end CQL.LowPriority
