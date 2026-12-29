module

public import CQL.Degree.LocalDegree

/-!
# Additivity over labelled slices at a regular comparison level

Each root belongs to exactly one window. Only the windows with the
chosen label contribute. No assumption is made on how many points
lie in any particular window.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set CQL.Orientation
open scoped Classical

variable {ι J : Type*} [Fintype ι] {F : Space ι → Space ι}

omit [Fintype ι] in
theorem tally_sum (hf : (zeros F).Finite) (U : Set (Space ι)) :
    tally F U = ∑ x ∈ hf.toFinset, if x ∈ U then orientation F x else 0 := by
  have he : Function.support (marker F U) ⊆ (↑hf.toFinset : Set (Space ι)) := by
    intro x hx
    refine hf.mem_toFinset.mpr ?_
    by_contra hn
    exact hx (by simp [marker,hn])
  rw [tally,finsum_eq_sum_of_support_subset _ he]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [marker,hf.mem_toFinset.mp hx]

omit [Fintype ι] in
theorem tally_slices (hf : (zeros F).Finite) (U : Set (Space ι))
    (s : Finset J) (W : J → Set (Space ι)) (P : J → Prop)
    (hc : ∀ x ∈ zeros F, ∃ i ∈ s, x ∈ W i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j))
    (hl : ∀ i ∈ s, ∀ x ∈ zeros F, x ∈ W i → (x ∈ U ↔ P i)) :
    tally F U = ∑ i ∈ s, if P i then tally F (W i) else 0 := by
  rw [tally_sum hf]
  have hw (i : J) : (if P i then tally F (W i) else 0) =
      ∑ x ∈ hf.toFinset, if P i ∧ x ∈ W i then orientation F x else 0 := by
    by_cases h : P i
    · simp [tally_sum hf,h]
    · simp [h]
  simp_rw [hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hz := hf.mem_toFinset.mp hx
  obtain ⟨i,hi,hu⟩ := hc x hz
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [hu,hl i hi x hz hu]
  intro j hj hne
  exact ite_eq_right fun h => disjoint_left.mp (hd j hj i hi hne) h.2 hu

theorem tally_regular (h : Good F) (U : Set (Space ι)) :
    tally F U = ∑ x ∈ h.finite.toFinset, if x ∈ U then index F x else 0 := by
  rw [tally_sum h.finite]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hz := h.finite.mem_toFinset.mp hx
  rw [index_regular ⟨h.smooth,h.bound⟩ hz (h.regular x hz)]

end CQL.Degree
