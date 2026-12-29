module

public import CQL.Bayesian.LargeNumbers

/-!
# Realized choices and posterior means

The table of potential rewards is never itself an input to a likelihood.
The chronological record contains one observed action and outcome per date.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian
open Filter MeasureTheory
open scoped Topology

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y]
    {H : MenuSupport S} {α : Law (Selector H)}

def realized (x : ℕ → Draw α Y) (u : ℕ → S) (k : ℕ) : S × Y :=
  (u k,(x k).2.2 (u k))

def record (x : ℕ → Draw α Y) (u : ℕ → S) (n : ℕ) :=
  (List.range n).map (realized x u)

def visitsTo (u : ℕ → S) (s : S) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if u k = s then (1 : ℝ) else 0

def paidTo (v : Y → ℝ) (x : ℕ → Draw α Y) (u : ℕ → S) (s : S) (n : ℕ) :=
  ∑ k ∈ Finset.range n, if u k = s then v ((x k).2.2 s) else 0

def intended (x : ℕ → Draw α Y) (k : ℕ) : S := prescribed (x k)

omit [Fintype Y] in
theorem record_congr {x : ℕ → Draw α Y} {u w : ℕ → S} {n : ℕ}
    (h : ∀ k < n, u k = w k) : record x u n = record x w n := by
  refine List.map_congr_left fun k hk => ?_
  simp [realized,h k (List.mem_range.mp hk)]

omit [Fintype S] [Fintype Y] in
theorem stats_append (v : Y → ℝ) (s : S) (l : List (S × Y)) (p : S × Y) :
    visits s (l ++ [p]) = visits s l + (if p.1 = s then 1 else 0) ∧
    earnings v s (l ++ [p]) = earnings v s l + (if p.1 = s then v p.2 else 0) := by
  induction l with
  | nil => simp [visits,earnings]
  | cons q l ih => simp only [List.cons_append,visits,earnings,ih.1,ih.2,add_assoc,and_self]

omit [Fintype Y] in
theorem record_stats (v : Y → ℝ) (x : ℕ → Draw α Y) (u : ℕ → S) (s : S) (n : ℕ) :
    (visits s (record x u n) : ℝ) = visitsTo u s n ∧
    earnings v s (record x u n) = paidTo v x u s n := by
  induction n with
  | zero => simp [record,visits,earnings,visitsTo,paidTo]
  | succ n ih =>
    have he : record x u (n+1) = record x u n ++ [realized x u n] := by
      simp only [record,List.range_succ,List.map_append,List.map_singleton]
    have ht := stats_append v s (record x u n) (realized x u n)
    rw [he,ht.1,ht.2,Nat.cast_add,ih.1,ih.2]
    simp only [visitsTo,paidTo,Finset.sum_range_succ]
    by_cases h : u n = s <;> simp [realized,h]

omit [Fintype Y] in
theorem intended_stats (v : Y → ℝ) (x : ℕ → Draw α Y) (s : S) (n : ℕ) :
    visitsTo (intended x) s n = totalAt (hit s) x n ∧
    paidTo v x (intended x) s n =
      totalAt (fun d => if prescribed d = s then v (d.2.2 s) else 0) x n := by
  exact ⟨rfl,rfl⟩

namespace Model
variable {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} [DecidableEq Y]

def values (a : S → Y → ℝ) (x : ℕ → Draw α Y) (u : ℕ → S) (n : ℕ) : Valuation S :=
  prediction D.reward (post a (record x u n))

theorem values_eq [Nonempty Y] {a : S → Y → ℝ} (ha : PositiveShapes a)
    (x : ℕ → Draw α Y) (u : ℕ → S) (n : ℕ) (s : S) :
    D.values a x u n s = (shapeMass a s * prediction D.reward a s + paidTo D.reward x u s n) /
      (shapeMass a s + visitsTo u s n) := by
  rw [values,harmonic _ _ ha,(record_stats D.reward x u s n).1,
    (record_stats D.reward x u s n).2]

theorem intended_values [Nonempty Y] {a : S → Y → ℝ} (ha : PositiveShapes a)
    (x : ℕ → Draw α Y) (n : ℕ) (s : S) :
    D.values a x (intended x) n s =
      (shapeMass a s * prediction D.reward a s + totalAt (D.receipt s) x n) /
      (shapeMass a s + totalAt (hit s) x n) :=
  D.values_eq ha x _ n s

end Model
end CQL.Bayesian
