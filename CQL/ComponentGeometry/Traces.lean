module

public import CQL.ComponentGeometry.Homotopy
public import CQL.Ends.Counting
public import CQL.Direct.ConnectedComponents
import Mathlib.Topology.Separation.Regular

/-!
# Compact component traces and their isolation

December 24, lines 2884–2892. Graph coordinates here are sensitivity
first. We use the ambient closure, including at the two ends of the
slab. The same construction allows an empty trace and a zero endpoint.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Direct Degree Ends FoldIndex Regularity.Continuation
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {C D U : Set (ℝ × Valuation S)} {b β : Sensitivity}

def componentTrace (T : ReducedTree S) (C : Set (ℝ × Valuation S)) (b : Sensitivity) :=
  C ∩ (Icc (0 : ℝ) (b : ℝ) ×ˢ payoffBox T)

def slab (T : ReducedTree S) (b : Sensitivity) :=
  Icc (0 : ℝ) (b : ℝ) ×ˢ outerBox T

theorem component_paths (hc : Component T C) : IsPathConnected C := by
  obtain ⟨z,hz,rfl⟩ := hc
  have he : pathComponentIn (equilibriumGraph T) z = connectedComponentIn (equilibriumGraph T) z :=
    (connected_components T).2 z hz
  rw [← he]
  exact isPathConnected_pathComponentIn hz

theorem trace_compact (hc : Component T C) (b : Sensitivity) :
    IsCompact (componentTrace T C b) :=
  (isCompact_Icc.prod (isCompact_payoffBox T)).inter_left hc.closed

theorem traces_disjoint (hc : Component T C) (hd : Component T D) (hne : C ≠ D)
    (b : Sensitivity) : Disjoint (componentTrace T C b) (componentTrace T D b) :=
  disjoint_left.mpr fun _ hp hq => hne (hc.eq_of_common hd hp.1 hq.1)

/-- The selected correspondence is upper hemicontinuous in its own
right. Its values need not be nonempty. -/
theorem component_upper (hc : Component T C) : UpperHemicontinuous (slices C) := by
  intro t
  have h : Continuous (fun z : Sensitivity × Valuation S => ((z.1 : ℝ),z.2)) :=
    (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
  exact upper_of_closed (isCompact_payoffBox T)
    (.of_forall fun γ _ hv => sveSet_subset_payoffBox T γ (hc.equilibrium hv))
    (hc.closed.preimage h)

/-- The first clause displays a relatively open set of the slab. We
arrange even its ambient closure to remain within the enlarged box. -/
structure Isolation (T : ReducedTree S) (C : Set (ℝ × Valuation S)) (b : Sensitivity)
    (U : Set (ℝ × Valuation S)) : Prop where
  domain : ∃ W, IsOpen W ∧ U = slab T b ∩ W
  inside : closure U ⊆ slab T b
  covers : componentTrace T C b ⊆ U
  meets : closure U ∩ equilibriumGraph T = componentTrace T C b

/-- If the entire trace is absent, the empty open set is itself a
valid isolating domain. -/
theorem isolate_empty (he : componentTrace T C b = ∅) : Isolation T C b ∅ where
  domain := ⟨∅,isOpen_empty,(inter_empty _).symm⟩
  inside := by simp
  covers := he.subset
  meets := by simp [he]

private theorem other_closed (hc : Component T C) : IsClosed (equilibriumGraph T \ C) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  by_cases h : p ∈ C
  · filter_upwards [hc.near h] with z hz
    exact fun hg => hg.2 (hz hg.1)
  have hn : p ∉ equilibriumGraph T := fun hg => hp ⟨hg,h⟩
  filter_upwards [(graph_closed T).isOpen_compl.mem_nhds hn] with z hz
  exact fun hg => hz hg.1

theorem isolate (hc : Component T C) (b : Sensitivity) :
    ∃ U, Isolation T C b U := by
  let V := (equilibriumGraph T \ C)ᶜ ∩ Prod.snd ⁻¹' outerBox T
  have ho : IsOpen V :=
    (other_closed hc).isOpen_compl.inter ((outerBox_open T).preimage continuous_snd)
  have hs : C ⊆ V := fun p hp =>
    ⟨fun h => h.2 hp,payoff_subset T (sveSet_subset_payoffBox T _ (hc.subgraph hp).2)⟩
  obtain ⟨W,hw,hcW,hW⟩ := normal_exists_closure_subset hc.closed ho hs
  let A := slab T b ∩ W
  have ha : closure A ⊆ V := (closure_mono inter_subset_right).trans hW
  have hi : closure A ⊆ slab T b := by
    have ht : closure A ⊆ Prod.fst ⁻¹' Icc (0 : ℝ) (b : ℝ) :=
      closure_minimal (fun _ hz => hz.1.1) (isClosed_Icc.preimage continuous_fst)
    exact fun _ hz => ⟨ht hz,(ha hz).2⟩
  have cover : componentTrace T C b ⊆ A :=
    fun _ hz => ⟨⟨hz.2.1,payoff_subset T hz.2.2⟩,hcW hz.1⟩
  refine ⟨A,⟨W,hw,rfl⟩,hi,cover,Subset.antisymm ?_ ?_⟩
  · rintro p ⟨hp,hg⟩
    exact ⟨by_contra fun hn => (ha hp).1 ⟨hg,hn⟩,(hi hp).1,sveSet_subset_payoffBox T _ hg.2⟩
  exact fun _ hz => ⟨subset_closure (cover hz),hc.subgraph hz.1⟩

namespace Isolation

theorem relative_open (h : Isolation T C b U) :
    IsOpen ((Subtype.val : slab T b → ℝ × Valuation S) ⁻¹' U) := by
  obtain ⟨W,hw,he⟩ := h.domain
  refine isOpen_induced_iff.mpr ⟨W,hw,?_⟩
  ext p
  simp [he]

theorem slice_open (h : Isolation T C b U) (hβ : β ≤ b) : IsOpen (slices U β) := by
  obtain ⟨W,hw,he⟩ := h.domain
  have e : slices U β = outerBox T ∩ Prod.mk (β : ℝ) ⁻¹' W := by
    rw [he]
    ext x
    exact ⟨fun hx => ⟨hx.1.2,hx.2⟩,fun hx => ⟨⟨⟨β.coe_nonneg,hβ⟩,hx.1⟩,hx.2⟩⟩
  rw [e]
  exact (outerBox_open T).inter (hw.preimage (continuous_const.prodMk continuous_id))

theorem slice_bounded (h : Isolation T C b U) (β : Sensitivity) :
    Bornology.IsBounded (slices U β) :=
  (outerBox_bounded T).subset fun _ hv => (h.inside (subset_closure hv)).2

theorem owns (h : Isolation T C b U) (hβ : β ≤ b) {p : Valuation S} (hp : IsSVE T β p) :
    p ∈ slices U β ↔ p ∈ slices C β := by
  constructor
  · intro hm
    have he : ((β : ℝ),p) ∈ closure U ∩ equilibriumGraph T :=
      ⟨subset_closure hm,graph_point T hp⟩
    rw [h.meets] at he
    exact he.1
  exact fun hm => h.covers ⟨hm,⟨β.coe_nonneg,hβ⟩,sveSet_subset_payoffBox T β hp⟩

theorem avoids (h : Isolation T C b U) (hβ : β ≤ b) :
    Disjoint (sveSet T β) (frontier (slices U β)) := by
  have hs : closure (slices U β) ⊆ Prod.mk (β : ℝ) ⁻¹' closure U :=
    closure_minimal (fun _ hp => subset_closure hp)
      (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
  refine disjoint_left.mpr fun p hp hfr => hfr.2 ?_
  rw [(h.slice_open hβ).interior_eq]
  have he : ((β : ℝ),p) ∈ closure U ∩ equilibriumGraph T :=
    ⟨hs hfr.1,graph_point T hp⟩
  rw [h.meets] at he
  exact h.covers he

theorem degree_eq_label (h : Isolation T C b U) (hβ : β ≤ b) :
    degreeOn T β (slices U β) = indexSum T (slices C) β :=
  excision T β (U := slices U β) (V := slices C β) fun _ => h.owns hβ

end Isolation
end CQL.ComponentGeometry
