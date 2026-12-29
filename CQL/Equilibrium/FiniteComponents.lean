module

public import CQL.Equilibrium.IntervalComponents
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finiteness of components from finitely many exceptional levels

December Main Theorem 1(i), p. 14, line 545 and B.1(ii), p. 61,
lines 2761–2762. We count the two kinds of components of the full
graph separately. No continuation of a branch to its endpoints is used.
-/

public section

namespace CQL.Regularity

open Set

/-- A finite collection of cuts partitions the positive half-line away
from the cuts by recording which cuts are strictly to the left. Some
patterns can give empty intervals. -/
private theorem cut_intervals {C : Set ℝ} (hC : C.Finite) :
    ∃ U : Set C → Set ℝ,
      (∀ A, IsOpen (U A) ∧ IsPreconnected (U A) ∧ U A ⊆ Ioi 0 \ C) ∧
      ∀ t ∈ Ioi 0 \ C, ∃ A, t ∈ U A := by
  classical
  let _ : Finite C := hC
  let side (A : Set C) (c : C) := if c ∈ A then Ioi (c : ℝ) else Iio (c : ℝ)
  let U (A : Set C) := Ioi (0 : ℝ) ∩ ⋂ c : C, side A c
  refine ⟨U,?_,?_⟩
  · intro A
    have hs (c : C) : IsOpen (side A c) ∧ OrdConnected (side A c) := by
      unfold side
      split
      · exact ⟨isOpen_Ioi,ordConnected_Ioi⟩
      · exact ⟨isOpen_Iio,ordConnected_Iio⟩
    refine ⟨isOpen_Ioi.inter (isOpen_iInter_of_finite fun c => (hs c).1),
      (ordConnected_Ioi.inter (ordConnected_iInter fun c => (hs c).2)).isPreconnected,?_⟩
    rintro t ⟨ht,hside⟩
    refine ⟨ht,fun htc => ?_⟩
    have h := mem_iInter.mp hside (⟨t,htc⟩ : C)
    by_cases ha : (⟨t,htc⟩ : C) ∈ A <;> simp [side,ha] at h
  · rintro t ⟨ht,htc⟩
    refine ⟨{c | (c : ℝ) < t},ht,mem_iInter.mpr ?_⟩
    intro c
    by_cases h : (c : ℝ) < t
    · simp [side,h]
    · have hlt : t < (c : ℝ) := lt_of_le_of_ne (le_of_not_gt h) (fun e => htc (e ▸ c.property))
      simp [side,h,hlt]

/-- Every path component of a subset meets at most one global component
of each kind. No relative closedness of the subset is needed. -/
private theorem finite_component_images {X : Type*} [TopologicalSpace X] {G U : Set X}
    (hu : U ⊆ G) (hf : (pathComponentIn U '' U).Finite) :
    (connectedComponentIn G '' U).Finite ∧ (pathComponentIn G '' U).Finite := by
  have aux (f : X → Set X) (h : ∀ A, IsPathConnected A → A ⊆ G → (f '' A).Subsingleton) :
      (f '' U).Finite := by
    have hfin : (⋃ A ∈ pathComponentIn U '' U, f '' A).Finite := by
      apply hf.biUnion
      rintro _ ⟨p,hp,rfl⟩
      exact (h _ (isPathConnected_pathComponentIn hp) (pathComponentIn_subset.trans hu)).finite
    refine hfin.subset ?_
    rintro _ ⟨p,hp,rfl⟩
    exact mem_biUnion (mem_image_of_mem _ hp) (mem_image_of_mem _ (mem_pathComponentIn_self hp))
  constructor
  · refine aux _ ?_
    rintro A ha hs _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact connectedComponentIn_eq (ha.isConnected.isPreconnected.subset_connectedComponentIn hx hs hy)
  · refine aux _ ?_
    rintro A ha hs _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (pathComponentIn_congr (ha.subset_pathComponentIn hx hs hy)).symm

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Given finitely many positive cuts, regularity elsewhere and finiteness
of the fibers at the cuts, the full nonnegative SVE graph has only finitely
many connected components and only finitely many path components. -/
theorem sve_components_finite (T : ReducedTree S) {C : Set ℝ}
    (hC : C.Finite) (hpos : C ⊆ Ioi 0)
    (hreg : ∀ β : Sensitivity, (β : ℝ) ∉ C → Regular T β)
    (hf : ∀ β : Sensitivity, (β : ℝ) ∈ C → (sveSet T β).Finite) :
    let G := {z : ℝ × Valuation S | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}
    (connectedComponentIn G '' G).Finite ∧ (pathComponentIn G '' G).Finite := by
  intro G
  let _ : Finite C := hC
  obtain ⟨U,hU,hcover⟩ := cut_intervals hC
  let H := ⋃ t ∈ insert (0 : ℝ) C, Prod.mk t '' sveSet T t.toNNReal
  have hH : H.Finite := by
    apply (hC.insert 0).biUnion
    intro t ht
    apply Set.Finite.image
    rcases mem_insert_iff.mp ht with rfl | ht'
    · rw [Real.toNNReal_zero,sveSet_zero]
      exact finite_singleton _
    · exact hf t.toNNReal (by rw [Real.coe_toNNReal t (le_of_lt (hpos ht'))]; exact ht')
  let R (A : Set C) := {z : ℝ × Valuation S | z.1 ∈ U A ∧ IsSVE T z.1.toNNReal z.2}
  have hR (A : Set C) :
      (connectedComponentIn G '' R A).Finite ∧ (pathComponentIn G '' R A).Finite := by
    obtain ⟨ho,hc,hs⟩ := hU A
    refine finite_component_images (fun z hz => ⟨le_of_lt (hs hz.1).1,hz.2⟩) ?_
    rcases (U A).eq_empty_or_nonempty with hem | hn
    · have hr : R A = ∅ := by ext; simp [R,hem]
      rw [hr,image_empty]
      exact finite_empty
    exact (interval_components_finite T ho hn hc (fun _ ht => (hs ht).1)
      (fun β hβ => hreg β (hs hβ).2)).2
  have aux (f : (ℝ × Valuation S) → Set (ℝ × Valuation S))
      (h : ∀ A, (f '' R A).Finite) : (f '' G).Finite := by
    refine ((hH.image f).union (finite_iUnion h)).subset ?_
    rintro _ ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
    by_cases hcut : t ∈ insert (0 : ℝ) C
    · exact Or.inl (mem_image_of_mem _ (mem_biUnion hcut ⟨v,hv,rfl⟩))
    · have ht' : 0 < t := lt_of_le_of_ne ht (fun e => hcut (Or.inl e.symm))
      obtain ⟨A,hA⟩ := hcover t ⟨ht',fun htc => hcut (Or.inr htc)⟩
      exact Or.inr (mem_iUnion.mpr ⟨A,mem_image_of_mem _ (show (t,v) ∈ R A from ⟨hA,hv⟩)⟩)
  exact ⟨aux _ (fun A => (hR A).1),aux _ (fun A => (hR A).2)⟩

end CQL.Regularity
