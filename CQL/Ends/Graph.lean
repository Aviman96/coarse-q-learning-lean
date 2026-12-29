module

public import CQL.Ends.Truncation
public import CQL.Degree.Application
public import CQL.Folds.GenericFolds

/-!
# A uniform two-point bound on high component slices

The real coordinates from the Morse graph are in valuation-first
order, while the component degree uses sensitivity first. At regular
points use sensitivity as the local parameter itself.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity ExpTangent
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β B : Sensitivity} {U V : Set (ℝ × Valuation S)}
    {p : ℝ × Valuation S} {v w : Valuation S}

def Component (T : ReducedTree S) (U : Set (ℝ × Valuation S)) : Prop :=
  U ∈ connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T

theorem principal_is_component (T : ReducedTree S) : Component T (principal T) :=
  principal_component T

theorem Component.subgraph (hu : Component T U) : U ⊆ equilibriumGraph T := by
  obtain ⟨_,_,rfl⟩ := hu
  exact connectedComponentIn_subset _ _

theorem Component.equilibrium (hu : Component T U) (hv : v ∈ slices U β) :
    IsSVE T β v := by
  have h := hu.subgraph hv
  simpa only [Real.toNNReal_coe] using h.2

theorem Component.connected (hu : Component T U) : IsConnected U := by
  obtain ⟨_,h,rfl⟩ := hu
  exact isConnected_connectedComponentIn_iff.mpr h

theorem Component.closed (hu : Component T U) : IsClosed U := by
  obtain ⟨_,h,rfl⟩ := hu
  rw [connectedComponentIn_eq_image h]
  exact (graph_closed T).isClosedMap_subtype_val _ isClosed_connectedComponent

theorem Component.at_point (hu : Component T U) (hp : p ∈ U) :
    U = connectedComponentIn (equilibriumGraph T) p := by
  obtain ⟨_,_,rfl⟩ := hu
  exact connectedComponentIn_eq hp

theorem Component.eq_of_common (hu : Component T U) (hv : Component T V)
    (hp : p ∈ U) (hq : p ∈ V) : U = V :=
  (hu.at_point hp).trans (hv.at_point hq).symm

theorem Component.near (hu : Component T U) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, q ∈ equilibriumGraph T → q ∈ U := by
  filter_upwards [component_near T p] with q hq h
  rw [hu.at_point hp,← hq h]
  exact mem_connectedComponentIn h

theorem last_regular (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ))
    (hβ : B < β) : Regular T β :=
  regular_outside T (fun h => hβ.not_ge (hb.2 (mem_insert_of_mem _ h)))

private theorem coordinate (hm : MorseGraph T) (hp : p ∈ equilibriumGraph T) :
    ∃ u x, Coordinate T p.swap u x := by
  obtain ⟨u,x,hx,_⟩ := hm.chart _ _ hp.2
  rw [Real.coe_toNNReal _ hp.1] at hx
  exact ⟨u,x,hx⟩

theorem graph_parameter (hm : MorseGraph T) (p : ℝ × Valuation S)
    (hp : p ∈ equilibriumGraph T) :
    ∃ u, LocalParameter (equilibriumGraph T) p u := by
  obtain ⟨u,x,hx⟩ := coordinate hm hp
  let W := {q : ℝ × Valuation S | AnalyticAt ℝ u q.swap ∧
    (q ∈ equilibriumGraph T → x (u q.swap) = q.swap)}
  have hw : W ∈ 𝓝 p := by
    filter_upwards [(continuous_swap.tendsto p).eventually hx.parameter.eventually_analyticAt,
      (continuous_swap.tendsto p).eventually hx.left] with q hq hy
    exact ⟨hq,fun hg => (hy ((mem_graph _ _).mpr hg)).2⟩
  refine ⟨u ∘ Prod.swap,W,hw,fun q hq =>
    (hq.1.continuousAt.comp continuous_swap.continuousAt).continuousWithinAt,?_⟩
  intro q hq r hr he
  have hqr : q.swap = r.swap :=
    (hq.2.2 hq.1).symm.trans ((congrArg x he).trans (hr.2.2 hr.1))
  exact congrArg Prod.swap hqr

theorem graph_linked (hm : MorseGraph T) (p : ℝ × Valuation S)
    (hp : p ∈ equilibriumGraph T) :
    ∀ᶠ q in 𝓝 p, q ∈ equilibriumGraph T → Linked (equilibriumGraph T) p q := by
  obtain ⟨u,x,hx⟩ := coordinate hm hp
  obtain ⟨l,r,h0,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hx.curve.eventually_analyticAt.and hx.right)
  have hc : ContinuousAt (u ∘ Prod.swap) p := hx.parameter.continuousAt.comp continuous_swap.continuousAt
  have h0' : (u ∘ Prod.swap) p ∈ Ioo l r := by simpa only [Function.comp_apply,hx.center] using h0
  filter_upwards [(continuous_swap.tendsto p).eventually hx.left,
    hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0')] with q hq hq' hg
  obtain ⟨hb,he⟩ := hq ((mem_graph _ _).mpr hg)
  have hI : uIcc 0 (u q.swap) ⊆ Ioo l r := ordConnected_Ioo.uIcc_subset h0 hq'
  have hJ : uIcc 0 (u q.swap) ⊆ Ici (-p.1) :=
    ordConnected_Ici.uIcc_subset (neg_nonpos.mpr hp.1) (neg_le_iff_add_nonneg'.mpr hb)
  have hm' (t : ℝ) (ht : t ∈ uIcc 0 (u q.swap)) :=
    (hs (hI ht)).2 (neg_le_iff_add_nonneg'.mp (hJ ht))
  have hl : Linked (equilibriumGraph T) ((x 0).swap) ((x (u q.swap)).swap) := by
    refine Linked.of_parameter (f := Prod.swap ∘ x) (t := u q.swap) ?_ ?_ ?_
    · exact fun t ht => (continuous_swap.continuousAt.comp
        (hs (hI ht)).1.continuousAt).continuousWithinAt
    · intro a ha b hb' he'
      have e : x a = x b := congrArg Prod.swap he'
      exact (hm' a ha).2.symm.trans ((congrArg u e).trans (hm' b hb').2)
    · exact fun t ht => (mem_graph T _).mp (hm' t ht).1
  rwa [hx.base,he,Prod.swap_swap,Prod.swap_swap] at hl

/-- Injectivity of sensitivity itself is available at every regular root. -/
theorem regular_parameter (hp : p ∈ equilibriumGraph T)
    (hr : RegularAt T p.1.toNNReal p.2) :
    LocalParameter (equilibriumGraph T) p Prod.fst := by
  obtain ⟨u,x,hx,_,he⟩ := regular_coordinate hp.2 hr
  rw [Real.coe_toNNReal _ hp.1] at hx he
  let W := {q : ℝ × Valuation S | q ∈ equilibriumGraph T → x (u q.swap) = q.swap}
  have hw : W ∈ 𝓝 p := by
    filter_upwards [(continuous_swap.tendsto p).eventually hx.left] with q hq hg
    exact (hq ((mem_graph _ _).mpr hg)).2
  have hu (q : ℝ × Valuation S) (hq : q ∈ equilibriumGraph T ∩ W) :
      p.1 + u q.swap = q.1 := by rw [← he,hq.2 hq.1]; rfl
  refine ⟨W,hw,continuous_fst.continuousOn,?_⟩
  intro q hq r hr' eq
  have e := add_left_cancel ((hu q hq).trans (eq.trans (hu r hr').symm))
  have e' : q.swap = r.swap :=
    (hq.2 hq.1).symm.trans ((congrArg x e).trans (hr'.2 hr'.1))
  exact congrArg Prod.swap e'

theorem tail_parameter (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ))
    (hβ : B < β) (p : ℝ × Valuation S) (hp : p ∈ equilibriumGraph T)
    (hle : (β : ℝ) ≤ p.1) :
    LocalParameter (equilibriumGraph T) p Prod.fst := by
  have hgt : B < p.1.toNNReal := by
    change (B : ℝ) < (p.1.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hp.1]
    exact lt_of_lt_of_le hβ hle
  exact regular_parameter hp (last_regular hb hgt _ hp.2)

/-- The upper bound is uniform over the components and the entire
unbounded interval, even if several folds share a critical level. -/
theorem Component.pair (hu : Component T U) (hm : MorseGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) (hβ : B < β)
    (hv : v ∈ slices U β) (hw : w ∈ slices U β) (hne : v ≠ w) :
    slices U β = {v,w} := by
  ext z
  constructor
  · intro hz
    rcases at_most_two hu.connected.2 hu.subgraph (graph_linked hm) (graph_parameter hm)
      continuous_fst (tail_parameter hb hβ) hv hw hz (fun e => hne (congrArg Prod.snd e))
      rfl rfl rfl with he | he
    · exact Or.inl (congrArg Prod.snd he)
    exact Or.inr (congrArg Prod.snd he)
  rintro (rfl | h)
  · exact hv
  exact (show z = w from h).symm ▸ hw

end CQL.Ends
