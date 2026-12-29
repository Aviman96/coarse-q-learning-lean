module

public import CQL.NestedDisks.Order
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countable cofinal selection at the inner end

December 24, E.6, lines 5796–5800. Start at any prescribed member.
A countable subcollection of the closed regions has the same intersection.
At each step choose a member strictly inside the current cycle and below
the next region of this subcollection. In an open family the transverse
section provides the needed strict descent.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter PeriodRegion
open scoped Topology

variable {ι : Type*} {D : Set Plane} {F : Plane → Plane}
  (A : ι → Cycle D F) (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
include hD hF

/-- No analyticity consequences concerning isolated cycles and no source
hypothesis enter this selection. -/
theorem cofinal (i₀ : ι)
    (ht : ∀ i j, (A i).disk ⊆ (A j).disk ∨ (A j).disk ⊆ (A i).disk)
    (hd : ∀ i, ∃ j, (A j).disk ⊆ (A i).inner) :
    ∃ k : ℕ → ι, k 0 = i₀ ∧ (∀ n, (A (k (n+1))).disk ⊆ (A (k n)).inner) ∧
      Antitone (fun n => (A (k n)).disk) ∧
      (⋂ n, (A (k n)).disk) = (⋂ i, (A i).disk) ∧
      ∀ i, ∃ n, (A (k n)).disk ⊆ (A i).inner := by
  let _ : Nonempty ι := ⟨i₀⟩
  obtain ⟨f,hf⟩ := eq_closed_inter_nat (fun i => (A i).disk)
    (fun i => (A i).compact.isClosed)
  have both (i j : ι) : ∃ k, (A k).disk ⊆ (A i).inner ∧ (A k).disk ⊆ (A j).disk := by
    rcases ht i j with h | h
    · obtain ⟨k,hk⟩ := hd i
      exact ⟨k,hk,hk.trans ((A i).inner_subset.trans h)⟩
    obtain ⟨k,hk⟩ := hd j
    have hh : (A j).inner ⊆ (A i).inner := by
      rw [← (A i).interior_disk hD hF,← (A j).interior_disk hD hF]
      exact interior_mono h
    exact ⟨k,hk.trans hh,hk.trans (A j).inner_subset⟩
  choose g hg using both
  let k : ℕ → ι := Nat.rec i₀ (fun n i => g i (f n))
  have step (n : ℕ) : (A (k (n+1))).disk ⊆ (A (k n)).inner := (hg _ _).1
  have he : (⋂ n, (A (k n)).disk) = (⋂ i, (A i).disk) := by
    refine Subset.antisymm ?_ (subset_iInter fun n => iInter_subset _ (k n))
    rw [← hf]
    exact subset_iInter fun n => (iInter_subset (fun m => (A (k m)).disk) (n+1)).trans
      (hg (k n) (f n)).2
  refine ⟨k,rfl,step,antitone_nat_of_succ_le (fun n => (step n).trans (A (k n)).inner_subset),
    he,?_⟩
  intro i
  have hnot : ¬ ∀ n, (A i).disk ⊆ (A (k n)).disk := by
    intro hn
    obtain ⟨j,hj⟩ := hd i
    have sub := subset_iInter hn
    rw [he] at sub
    have h := hj (mem_iInter.mp (sub ((A i).in_disk (mem_range_self 0))) j)
    exact h.1 (mem_range_self 0)
  obtain ⟨n,hn⟩ := not_forall.mp hnot
  have sub := (ht i (k n)).resolve_left hn
  exact ⟨n,(A (k n)).strict_subset (A i) hD hF ((A (k n)).in_disk.trans sub)
    (fun h => hn ((A (k n)).same_disk (A i) hD hF h).symm.subset)⟩

theorem inward (ho : IsOpen (⋃ i, (A i).orbit)) (i : ι) :
    ∃ j, (A j).disk ⊆ (A i).inner := by
  have hm : (A i).γ 0 ∈ ⋃ j, (A j).orbit := mem_iUnion.mpr ⟨i,mem_range_self 0⟩
  obtain ⟨x,hx,hi⟩ := (A i).sec.inner_near (ho.mem_nhds hm)
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact ⟨j,(A j).inside_of_meet (A i) hD hF hj hi⟩

/-- The selected sequence starts at the given cycle and approaches the
inner end of the entire open family. The common point need not be a source. -/
theorem cofinal_open (i₀ : ι) {x : Plane}
    (hx : ∀ i, x ∈ (A i).inner) (ho : IsOpen (⋃ i, (A i).orbit)) :
    ∃ k : ℕ → ι, k 0 = i₀ ∧ (∀ n, (A (k (n+1))).disk ⊆ (A (k n)).inner) ∧
      Antitone (fun n => (A (k n)).disk) ∧
      (⋂ n, (A (k n)).disk) = (⋂ i, (A i).disk) ∧
      ∀ i, ∃ n, (A (k n)).disk ⊆ (A i).inner := by
  refine cofinal A hD hF i₀ ?_ (inward A hD hF ho)
  intro i j
  rcases (A i).nested_of_common (A j) hD hF (hx i) (hx j) with h | h | h
  · exact Or.inl ((A i).same_disk (A j) hD hF h).subset
  · exact Or.inl (h.trans (A j).inner_subset)
  exact Or.inr (h.trans (A i).inner_subset)

end CQL.NestedDisks
