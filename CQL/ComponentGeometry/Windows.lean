module

public import CQL.ComponentGeometry.Traces
public import CQL.ComponentGeometry.Perturbation
import Mathlib.Topology.Separation.Hausdorff

/-!
# Disjoint fixed balls inside nearby open slices

December 24, lines 2892–2897. All balls are indexed by the roots of
the selected component at the reference level. The parameter filter is
relative to the full slab, so the conclusions include both endpoints.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Metric Direct Degree Ends FoldIndex
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {C U : Set (ℝ × Valuation S)} {b β : Sensitivity}

/-- The fixed comparison domain. Its index set can be empty. -/
def balls (C : Set (ℝ × Valuation S)) (β : Sensitivity) (r : Valuation S → ℝ) :=
  ⋃ p ∈ slices C β, ball p (r p)

/-- Closed balls lie inside the respective moving slices, while their
open interiors cover the nearby selected roots. -/
structure Windows (T : ReducedTree S) (C U : Set (ℝ × Valuation S)) (b β : Sensitivity)
    (r : Valuation S → ℝ) : Prop where
  positive : ∀ p ∈ slices C β, 0 < r p
  separate : (slices C β).PairwiseDisjoint (fun p => closedBall p (r p))
  isolated : ∀ p ∈ slices C β, Alone (Regularity.residual T β) p (r p)
  inside : ∀ᶠ γ in 𝓝[Iic b] β, ∀ p ∈ slices C β, closedBall p (r p) ⊆ slices U γ
  cover : ∀ᶠ γ in 𝓝[Iic b] β, slices C γ ⊆ balls C β r

private theorem cylinder (h : Isolation T C b U) (hc : Component T C)
    (hβ : β ≤ b) {p : Valuation S} (hp : p ∈ slices C β)
    {A : Set (Valuation S)} (ha : A ∈ 𝓝 p) :
    ∃ r > 0, closedBall p r ⊆ A ∧ Alone (Regularity.residual T β) p r ∧
      ∀ᶠ γ in 𝓝[Iic b] β, closedBall p r ⊆ slices U γ := by
  obtain ⟨W,hw,he⟩ := h.domain
  have hm : ((β : ℝ),p) ∈ U := (h.owns hβ (hc.equilibrium hp)).mpr hp
  rw [he] at hm
  have ht : Continuous (fun z : Sensitivity × Valuation S => ((z.1 : ℝ),z.2)) :=
    (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
  obtain ⟨J,hJ,B,hB,hJB⟩ := mem_nhds_prod_iff.mp
    ((ht.tendsto (β,p)).eventually (hw.mem_nhds hm.2))
  obtain ⟨a,ha',hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem ha hB) ((outerBox_open T).mem_nhds hm.1.2))
  obtain ⟨d,hd,hu⟩ := isolated_ball (Degree.finite T β) p
  have hsub := (closedBall_subset_closedBall (min_le_left a d)).trans hs
  refine ⟨_,lt_min ha' hd,fun _ hx => (hsub hx).1.1,hu.mono (min_le_right a d),?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hJ] with γ hγ hj
  intro v hv
  change ((γ : ℝ),v) ∈ U
  rw [he]
  exact ⟨⟨⟨γ.coe_nonneg,hγ⟩,(hsub hv).2⟩,
    hJB (show (γ,v) ∈ J ×ˢ B from ⟨hj,(hsub hv).1.2⟩)⟩

theorem Isolation.windows (h : Isolation T C b U) (hc : Component T C) (hβ : β ≤ b) :
    ∃ r, Windows T C U b β r := by
  have hf := hc.finite β
  obtain ⟨A,ha,hd⟩ := hf.t2_separation
  choose! r hr hs hu hi using fun p (hp : p ∈ slices C β) =>
    cylinder h hc hβ hp ((ha p).2.mem_nhds (ha p).1)
  have ho : IsOpen (balls C β r) := isOpen_biUnion (fun _ _ => isOpen_ball)
  have hv : slices C β ⊆ balls C β r := fun p hp =>
    mem_iUnion₂.mpr ⟨p,hp,mem_ball_self (hr p hp)⟩
  refine ⟨r,hr,?_,hu,(eventually_all_finite hf).mpr hi,?_⟩
  · intro p hp q hq hne
    exact (hd hp hq hne).mono (hs p hp) (hs q hq)
  exact ((component_upper hc).forall_isOpen β _ ho hv).filter_mono nhdsWithin_le_nhds

variable {r : Valuation S → ℝ}

theorem Windows.center (w : Windows T C U b β r) (hβ : β ≤ b) :
    ∀ p ∈ slices C β, closedBall p (r p) ⊆ slices U β :=
  mem_of_mem_nhdsWithin hβ w.inside

theorem Windows.closure_inside (w : Windows T C U b β r) (hc : Component T C) :
    ∀ᶠ γ in 𝓝[Iic b] β, closure (balls C β r) ⊆ slices U γ := by
  filter_upwards [w.inside] with γ hγ
  rw [balls,(hc.finite β).closure_biUnion]
  intro v hv
  obtain ⟨p,hp,hv⟩ := mem_iUnion₂.mp hv
  exact hγ p hp (closure_ball_subset_closedBall hv)

/-- Empty base slices persist locally, and the sum over the moving
slice vanishes throughout the same relative neighborhood. -/
theorem Isolation.empty_near (h : Isolation T C b U) (hc : Component T C)
    (he : slices C β = ∅) :
    ∀ᶠ γ in 𝓝[Iic b] β, slices C γ = ∅ ∧ sveSet T γ ∩ slices U γ = ∅ ∧
      degreeOn T γ (slices U γ) = 0 := by
  have ha := (component_upper hc).forall_isOpen β ∅ isOpen_empty he.subset
  filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds] with γ hγ hh
  have no (p) (hp : IsSVE T γ p) : p ∉ slices U γ :=
    fun hu => hh ((h.owns hγ hp).mp hu)
  exact ⟨subset_empty_iff.mp hh,eq_empty_of_forall_notMem fun p hp => no p hp.1 hp.2,
    degreeOn_empty T γ no⟩

end CQL.ComponentGeometry
