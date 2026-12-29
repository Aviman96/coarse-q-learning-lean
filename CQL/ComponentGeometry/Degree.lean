module

public import CQL.Degree.Application
import Mathlib.Topology.Separation.Hausdorff

/-!
# The open-set degree of an equilibrium residual

December 24, B.1, lines 2741–2747, 2809–2822 and 2884–2906. The sum of
local indices agrees with the signed count at every sufficiently small
regular target. This identifies the integer also at a singular level.
-/

@[expose] public section
noncomputable section
namespace CQL.ComponentGeometry
open Set Filter Metric Direct Degree Regularity CQL.Orientation
open scoped Topology Classical
variable {S : Type*} [Fintype S]

/-- Regular-value characterization at target zero. The first clause
rules out vacuity of the second, even for an empty open set. -/
def HasDegree (F : Valuation S → Valuation S) (U : Set (Valuation S)) (d : ℤ) : Prop :=
  (∀ δ > 0, ∃ b, ‖b‖ < δ ∧ Good (shifted F b)) ∧
  ∃ ε > 0, ∀ b, ‖b‖ < ε → Good (shifted F b) → tally (shifted F b) U = d

theorem HasDegree.unique {F : Valuation S → Valuation S} {U : Set (Valuation S)}
    {d e : ℤ} (h : HasDegree F U d) (k : HasDegree F U e) : d = e := by
  obtain ⟨ε,hε,he⟩ := h.2
  obtain ⟨δ,hδ,hd⟩ := k.2
  obtain ⟨b,hb,hg⟩ := h.1 _ (lt_min hε hδ)
  exact (he b (lt_min_iff.mp hb).1 hg).symm.trans (hd b (lt_min_iff.mp hb).2 hg)

/-- The displacement bound prevents shifted zeros escaping to infinity. -/
private theorem shifted_cover {F : Valuation S → Valuation S} (ha : Admissible F)
    {V : Set (Valuation S)} (ho : IsOpen V) (hs : zeros F ⊆ V) :
    ∀ᶠ b in 𝓝 (0 : Valuation S), zeros (shifted F b) ⊆ V := by
  obtain ⟨B,hB⟩ := ha.bound
  obtain ⟨ε,hε,he⟩ := min_norm ha.smooth.continuous
    ((isCompact_closedBall (0 : Valuation S) (B + 1)).diff ho)
    (fun _ hx hh => hx.2 (hs hh))
  filter_upwards [ball_mem_nhds (0 : Valuation S) (lt_min hε one_pos)] with b hb
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hb)
  intro x hx
  have heq : F x = b := sub_eq_zero.mp hx
  have hbound : x ∈ closedBall (0 : Valuation S) (B + 1) := by
    rw [mem_closedBall,dist_zero_right]
    exact (sub_add_cancel x (F x)) ▸
      (norm_add_le (x - F x) (F x)).trans (add_le_add (hB x) (heq.symm ▸ hb₂.le))
  by_contra hn
  exact hb₁.not_ge ((congrArg norm heq) ▸ he x ⟨hbound,hn⟩)

private theorem local_window {F : Valuation S → Valuation S} (ha : Admissible F)
    (hf : (zeros F).Finite) {p : Valuation S} {U W : Set (Valuation S)}
    (hp : p ∉ frontier U) (hw : W ∈ 𝓝 p) :
    ∃ V ⊆ W, IsOpen V ∧ p ∈ V ∧ (∀ x ∈ V, x ∈ U ↔ p ∈ U) ∧
      ∀ᶠ b in 𝓝 (0 : Valuation S), Good (shifted F b) →
        tally (shifted F b) V = Degree.index F p := by
  have hside : {x | x ∈ U ↔ p ∈ U} ∈ 𝓝 p := by
    by_cases h : p ∈ U
    · have h' : p ∈ interior U :=
        by_contra fun hn => hp ⟨subset_closure h,hn⟩
      simpa only [h,iff_true,ofPred_mem_eq] using mem_interior_iff_mem_nhds.mp h'
    have h' : p ∉ closure U := fun hc => hp ⟨hc,fun hi => h (interior_subset hi)⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h'] with x hx
    exact iff_of_false (fun hu => hx (subset_closure hu)) h
  obtain ⟨a,ha',hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hw hside)
  obtain ⟨r,hr,hu⟩ := isolated_ball hf p
  have hd := lt_min ha' hr
  have hv := (ball_subset_ball (min_le_left a r)).trans hs
  obtain ⟨ε,hε,he⟩ := index_certificate ha hd (hu.mono (min_le_right a r))
  refine ⟨_,hv.trans inter_subset_left,isOpen_ball,mem_ball_self hd,fun x hx => (hv hx).2,?_⟩
  filter_upwards [ball_mem_nhds (0 : Valuation S) hε] with b hb
  exact fun hg => he hg (close_shifted F p _ (mem_ball_zero_iff.mp hb))

/-- Excision by disjoint windows, with one common regular target for all
zeros. The windows are chosen on the appropriate side of the frontier. -/
theorem degree_by_indices {F : Valuation S → Valuation S} (ha : Admissible F)
    (hf : (zeros F).Finite) {U : Set (Valuation S)} (hu : Disjoint (zeros F) (frontier U)) :
    HasDegree F U (∑ p ∈ hf.toFinset, if p ∈ U then Degree.index F p else 0) := by
  obtain ⟨W,hw,hd⟩ := hf.t2_separation
  let s := hf.toFinset
  have hs (p) : p ∈ s ↔ p ∈ zeros F := hf.mem_toFinset
  choose! V hv ho hp hside he using fun p (h : p ∈ s) =>
    local_window ha hf (disjoint_left.mp hu ((hs p).mp h)) ((hw p).2.mem_nhds (hw p).1)
  have hc : zeros F ⊆ ⋃ p ∈ s, V p := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x,(hs x).mpr hx,hp x ((hs x).mpr hx)⟩
  have ht := shifted_cover ha (isOpen_biUnion (fun p h => ho p h)) hc
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (ht.and ((eventually_all_finset s).mpr he))
  refine ⟨fun _ hδ => ha.regular hδ,ε,hε,fun b hb hg => ?_⟩
  obtain ⟨hcover,htally⟩ := h (mem_ball_zero_iff.mpr hb)
  rw [tally_slices hg.finite U s V (fun p => p ∈ U)]
  · exact Finset.sum_congr rfl fun p h₁ => by rw [htally p h₁ hg]
  · intro x hx
    obtain ⟨p,hp',hx'⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨p,hp',hx'⟩
  · intro p hi q hj hn
    exact (hd ((hs p).mp hi) ((hs q).mp hj) hn).mono (hv p hi) (hv q hj)
  · exact fun p hi x _ hx => hside p hi x hx

variable [DecidableEq S] (T : ReducedTree S) (β : Sensitivity)

/-- Sum on a valuation set. It represents the Brouwer degree on an open
set whose frontier avoids the fiber, by `degreeOn_correct`. -/
def degreeOn (U : Set (Valuation S)) : ℤ := indexSum T (fun _ => U) β

theorem degreeOn_correct {U : Set (Valuation S)} (hu : Disjoint (sveSet T β) (frontier U)) :
    HasDegree (Regularity.residual T β) U (degreeOn T β U) := by
  have hz : Disjoint (zeros (Regularity.residual T β)) (frontier U) := by
    rwa [zeros_residual]
  have h := degree_by_indices (admissible T β) (Degree.finite T β) hz
  have he : (Degree.finite T β).toFinset = (finite_all_fibers T β).toFinset := by
    ext x
    simp [zeros_residual]
  rw [he] at h
  exact h

theorem excision {U V : Set (Valuation S)}
    (he : ∀ p, IsSVE T β p → (p ∈ U ↔ p ∈ V)) : degreeOn T β U = degreeOn T β V := by
  unfold degreeOn indexSum
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [he p ((finite_all_fibers T β).mem_toFinset.mp hp)]

theorem degreeOn_empty {U : Set (Valuation S)} (he : ∀ p, IsSVE T β p → p ∉ U) :
    degreeOn T β U = 0 := by
  unfold degreeOn indexSum
  exact Finset.sum_eq_zero fun p hp =>
    ite_eq_right (he p ((finite_all_fibers T β).mem_toFinset.mp hp))

theorem additivity {ι : Type*} (s : Finset ι) (V : ι → Set (Valuation S))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j)) :
    degreeOn T β (⋃ i ∈ s, V i) = ∑ i ∈ s, degreeOn T β (V i) := by
  unfold degreeOn indexSum
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ ⋃ i ∈ s, V i
  · obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp hp
    rw [ite_eq_left hp,Finset.sum_eq_single_of_mem i hi,ite_eq_left hpi]
    intro j hj hji
    exact ite_eq_right fun hpj => disjoint_left.mp (hd j hj i hi hji) hpj hpi
  rw [ite_eq_right hp]
  exact (Finset.sum_eq_zero fun i hi =>
    ite_eq_right (fun h => hp (mem_iUnion₂.mpr ⟨i,hi,h⟩))).symm

end CQL.ComponentGeometry
