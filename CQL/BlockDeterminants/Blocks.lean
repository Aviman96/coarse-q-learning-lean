module

public import CQL.BlockDeterminants.Forms

/-!
# Complex irreducibility on each co-occurrence component

The block is represented by its principal determinant in the full
polynomial ring. Variables in other components are still available
to a potential factorization.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Critical MvPolynomial Finset Matrix Relation
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (a : Omitted H) {w : Plane S} {i j k : S}

def minorPolynomial (w : Plane S) (s : Finset S) :=
  keep Sigma.fst s (polynomial a w)

def minorValue (A : Matrix S S ℝ) (s : Finset S) :=
  ((1 - A).toSquareBlockProp fun i => i ∈ s).det

theorem minor_eq (w : Plane S) (s : Finset S) :
    minorPolynomial a w s = ((1 - forms a w).toSquareBlockProp fun i => i ∈ s).det :=
  (row_forms a w).principal s

theorem eval_minor (x : Chart a) (s : Finset S) :
    realEval x.2 (minorPolynomial a x.1 s) = (minorValue (response a x) s : ℂ) := by
  rw [minor_eq]
  change _ = Complex.ofRealHom ((1 - response a x).toSquareBlockProp fun i => i ∈ s).det
  rw [RingHom.map_det,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change realEval x.2 ((1 : Matrix S S (MvPolynomial (Free a) ℂ)) i.val j.val -
      forms a x.1 i.val j.val) =
    Complex.ofRealHom ((1 : Matrix S S ℝ) i.val j.val - response a x i.val j.val)
  by_cases h : i.val = j.val <;> simp [Matrix.one_apply,h,eval_forms]

theorem minor_actual {p : Parameters H} {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE ⟨H,p⟩ β v) (s : Finset S) :
    realEval (extract a p β v) (minorPolynomial a (v,β) s) =
      (minorValue (jacobian ⟨H,p⟩ β v) s : ℂ) := by
  rw [← response_actual a hv]
  exact eval_minor a ((v,β),extract a p β v) s

def blockForms (w : Plane S) (k : S) :=
  (keep Sigma.fst (component H k)).mapMatrix (forms a w)

theorem block_forms (w : Plane S) (k : S) :
    RowForms Sigma.fst (blockForms a w k) := (row_forms a w).subset _

theorem block_eq (w : Plane S) (k : S) :
    minorPolynomial a w (component H k) = (1 - blockForms a w k).det := by
  rw [minorPolynomial,polynomial,RingHom.map_det,map_sub,map_one,blockForms]

theorem block_entry (w : Plane S) (k i j : S) :
    blockForms a w k i j = if i ∈ component H k then forms a w i j else 0 :=
  (row_forms a w).retain _ _ _

theorem block_degree (hb : w.2 ≠ 0) (hd : Distinct H w)
    (hi : i ∈ component H k) (ha : Active H i) :
    rowDegree Sigma.fst i (minorPolynomial a w (component H k)) = 1 := by
  rw [block_eq]
  apply (block_forms a w k).degree_one
  rw [block_entry,ite_eq_left hi]
  exact form_ne a hb hd ha (Together.same _ _)

theorem block_origin (w : Plane S) (k : S) :
    eval 0 (minorPolynomial a w (component H k)) = 1 := by
  rw [block_eq]
  have h := (block_forms a w k).origin
  rw [keep_empty] at h
  exact C_injective _ _ (h.trans (map_one C).symm)

theorem block_constant (w : Plane S) (h : ∀ i ∈ component H k, ¬Active H i) :
    minorPolynomial a w (component H k) = 1 := by
  have he : blockForms a w k = 0 := by
    apply Matrix.ext
    intro i j
    rw [block_entry]
    by_cases hi : i ∈ component H k
    · rw [ite_eq_left hi,inactive_form a (h i hi)]
      rfl
    rw [ite_eq_right hi]
    rfl
  rw [block_eq,he,sub_zero,det_one]

theorem block_irreducible (hb : w.2 ≠ 0) (hd : Distinct H w)
    (hne : ∃ i ∈ component H k, Active H i) :
    Irreducible (minorPolynomial a w (component H k)) := by
  have inside {i : S} (hi : ∃ j, blockForms a w k i j ≠ 0) :
      Linked H k i ∧ Active H i := by
    obtain ⟨j,hj⟩ := hi
    rw [block_entry] at hj
    by_cases hk : i ∈ component H k
    · refine ⟨mem_component.mp hk,Classical.byContradiction fun hn => hj ?_⟩
      rw [ite_eq_left hk,inactive_form a hn]
    exact (hj (ite_eq_right hk)).elim
  have edge {i j : S} (hi : Linked H k i) (ha : Active H i) (ht : Together H i j) :
      blockForms a w k i j ≠ 0 := by
    rw [block_entry,ite_eq_left (mem_component.mpr hi)]
    exact form_ne a hb hd ha ht
  rw [block_eq]
  apply (block_forms a w k).irreducible
  · obtain ⟨i,hi,ha⟩ := hne
    exact ⟨i,edge (mem_component.mp hi) ha (Together.same _ _)⟩
  intro i j hi hj
  obtain ⟨hki,ha⟩ := inside hi
  obtain ⟨hkj,hb'⟩ := inside hj
  have h := active_connected ((reverse_link hki).trans hkj) ha hb'
  clear hj hkj hb'
  induction h with
  | refl => exact .refl
  | @tail b c h₁ h₂ ih =>
    have hb' : Linked H i b := ReflTransGen.mono (r :=
      fun x y => Active H x ∧ Active H y ∧ x ≠ y ∧ Together H x y) (fun _ _ h' => h'.2.2) _ _ h₁
    have hkb := hki.trans hb'
    obtain ⟨ha',hb'',hn,ht⟩ := h₂
    exact ih.tail ⟨hn,edge hkb ha' ht,edge (hkb.trans (linked ht)) hb'' ht.symm⟩

theorem constant_iff (hb : w.2 ≠ 0) (hd : Distinct H w) (k : S) :
    (∃ z, minorPolynomial a w (component H k) = C z) ↔
      ∀ i ∈ component H k, ¬ Active H i := by
  constructor
  · rintro ⟨z,hz⟩ i hi ha
    have hg := block_degree a hb hd hi ha
    rw [hz,rowDegree,dilate_C,Polynomial.natDegree_C] at hg
    exact zero_ne_one hg
  exact fun h => ⟨1,(block_constant a w h).trans (map_one C).symm⟩

theorem connected_irreducible (hc : GraphConnected H) (hb : w.2 ≠ 0)
    (hd : Distinct H w) (hi : Active H i) : Irreducible (polynomial a w) := by
  have he : component H i = univ := eq_univ_iff_forall.mpr fun j => mem_component.mpr (hc i j)
  have hir := block_irreducible a hb hd ⟨i,self_component H i,hi⟩
  rwa [he,minorPolynomial,keep_all] at hir

theorem cofactor_coprime (hc : GraphConnected H) (hb : w.2 ≠ 0)
    (hd : Distinct H w) (hi : Active H i) :
    IsRelPrime (polynomial a w) (minorPolynomial a w (univ.erase i)) :=
  (row_forms a w).coprime_principal (connected_irreducible a hc hb hd hi)
    (form_ne a hb hd hi (Together.same _ _))

end CQL.BlockDeterminants
