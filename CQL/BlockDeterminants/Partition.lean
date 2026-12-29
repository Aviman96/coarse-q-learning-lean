module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Data.Fintype.Basic

/-!
# Grouping indeterminates by row

December 24, lines 3062–3071. The degree of a group is measured by scaling
all its variables by one fresh indeterminate. The remaining variables are
left formal, so there is no exceptional specialization to exclude.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open MvPolynomial Finset
variable {S I K : Type*} [DecidableEq S] [Field K] (r : I → S)

def keep (s : Finset S) : MvPolynomial I K →+* MvPolynomial I K :=
  eval₂Hom C fun x => if r x ∈ s then X x else 0

def dilate (i : S) : MvPolynomial I K →+* Polynomial (MvPolynomial I K) :=
  eval₂Hom (Polynomial.C.comp C) fun x =>
    if r x = i then Polynomial.X * Polynomial.C (X x) else Polynomial.C (X x)

def rowDegree (i : S) (p : MvPolynomial I K) := (dilate r i p).natDegree

@[simp] theorem keep_C (s : Finset S) (k : K) :
    keep r s (C k) = C k := eval₂Hom_C _ _ _

@[simp] theorem keep_X (s : Finset S) (x : I) :
    keep r s (X x : MvPolynomial I K) = if r x ∈ s then X x else 0 := eval₂Hom_X' _ _ _

@[simp] theorem dilate_C (i : S) (k : K) :
    dilate r i (C k) = Polynomial.C (C k) := eval₂Hom_C _ _ _

@[simp] theorem dilate_X (i : S) (x : I) :
    dilate r i (X x : MvPolynomial I K) =
      if r x = i then Polynomial.X * Polynomial.C (X x) else Polynomial.C (X x) :=
  eval₂Hom_X' _ _ _

theorem keep_keep (s t : Finset S) (p : MvPolynomial I K) :
    keep r s (keep r t p) = keep r (s ∩ t) p := by
  suffices (keep (K := K) r s).comp (keep r t) = keep r (s ∩ t) from
    DFunLike.congr_fun this p
  apply ringHom_ext (fun _ => by simp)
  intro x
  by_cases hs : r x ∈ s <;> by_cases ht : r x ∈ t <;> simp [hs,ht]

theorem keep_empty (p : MvPolynomial I K) : keep r ∅ p = C (eval 0 p) := by
  suffices keep (K := K) r ∅ = C.comp (eval 0) from DFunLike.congr_fun this p
  exact ringHom_ext (fun _ => by simp) (fun _ => by simp)

theorem at_one (i : S) (p : MvPolynomial I K) :
    Polynomial.eval 1 (dilate r i p) = p := by
  suffices (Polynomial.evalRingHom 1).comp (dilate (K := K) r i) = RingHom.id _ from
    DFunLike.congr_fun this p
  apply ringHom_ext (fun _ => by simp)
  intro x
  by_cases he : r x = i <;> simp [he]

theorem dilate_ne {p : MvPolynomial I K} (i : S) (h : p ≠ 0) : dilate r i p ≠ 0 := by
  intro he
  apply h
  rw [← at_one r i p,he,Polynomial.eval_zero]

theorem rowDegree_mul (i : S) {p q : MvPolynomial I K} (hp : p ≠ 0) (hq : q ≠ 0) :
    rowDegree r i (p*q) = rowDegree r i p + rowDegree r i q := by
  rw [rowDegree,map_mul,Polynomial.natDegree_mul (dilate_ne r i hp) (dilate_ne r i hq)]
  rfl

variable [Fintype S]

theorem keep_all (p : MvPolynomial I K) : keep r univ p = p := by
  suffices keep (K := K) r univ = RingHom.id _ from DFunLike.congr_fun this p
  exact ringHom_ext (fun _ => by simp) (fun _ => by simp)

theorem at_zero (i : S) (p : MvPolynomial I K) :
    Polynomial.eval 0 (dilate r i p) = keep r (univ.erase i) p := by
  suffices (Polynomial.evalRingHom 0).comp (dilate (K := K) r i) = keep r (univ.erase i) from
    DFunLike.congr_fun this p
  apply ringHom_ext (fun _ => by simp)
  intro x
  by_cases he : r x = i <;> simp [he]

theorem zero_degree_iff (i : S) (p : MvPolynomial I K) :
    rowDegree r i p = 0 ↔ keep r (univ.erase i) p = p := by
  constructor
  · intro h
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h
    exact (at_zero r i p).symm.trans ((by rw [hc,Polynomial.eval_C,Polynomial.eval_C] :
      Polynomial.eval 0 (dilate r i p) = Polynomial.eval 1 (dilate r i p)).trans (at_one r i p))
  · intro h
    have hc : (dilate (K := K) r i).comp (keep r (univ.erase i)) =
        Polynomial.C.comp (keep r (univ.erase i)) := by
      apply ringHom_ext (fun _ => by simp)
      intro x
      by_cases he : r x = i <;> simp [he]
    rw [rowDegree,← h,show dilate r i (keep r (univ.erase i) p) =
      Polynomial.C (keep r (univ.erase i) p) from DFunLike.congr_fun hc p]
    exact Polynomial.natDegree_C _

variable {r} {i j : S} {p q D : MvPolynomial I K}

theorem erase_of_degree_zero (h : rowDegree r i p = 0) (s : Finset S) :
    keep r s p = keep r (s.erase i) p := by
  have he : s ∩ univ.erase i = s.erase i := by ext x; simp [and_comm]
  exact (congrArg (keep r s) ((zero_degree_iff r i p).mp h).symm).trans
    ((keep_keep r _ _ p).trans (congrArg (fun t => keep r t p) he))

theorem nonconstant_factor (hd : keep r ∅ D = 1) (he : D = p*q) (hp : ¬IsUnit p) :
    ∃ i, rowDegree r i p ≠ 0 := by
  by_contra! h
  have hc (s : Finset S) : keep r s p = keep r ∅ p := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih => rw [erase_of_degree_zero (h i),erase_insert hi,ih]
  have h₀ := hc univ
  rw [keep_all] at h₀
  rw [he,map_mul,← h₀] at hd
  exact hp (isUnit_of_mul_isUnit_left (hd.symm ▸ isUnit_one : IsUnit (p * keep r ∅ q)))

/-- The factor constant terms cancel even without first normalizing them. -/
theorem split_pair (hd : keep r ∅ D = 1) (he : D = p*q)
    (hne : i ≠ j) (hi : rowDegree r i q = 0) (hj : rowDegree r j p = 0) :
    keep r {i,j} D = keep r {i} D * keep r {j} D := by
  have hp := erase_of_degree_zero hj {i,j}
  have hq := erase_of_degree_zero hi {i,j}
  have hp' := erase_of_degree_zero hj {j}
  have hq' := erase_of_degree_zero hi {i}
  simp [hne,erase_insert_of_ne] at hp hq hp' hq'
  rw [he,map_mul] at hd
  rw [he,map_mul,map_mul,map_mul,hp,hq,hp',hq']
  calc
    _ = keep r {i} p * keep r {j} q * (keep r ∅ p * keep r ∅ q) := by rw [hd,mul_one]
    _ = _ := by rw [mul_comm (keep r ∅ p),mul_mul_mul_comm,mul_comm (keep r {j} q)]

end CQL.BlockDeterminants
