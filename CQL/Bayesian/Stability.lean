module

public import CQL.Bayesian.Control

/-!
# A nonanticipating myopic implementation on the entire sample space

A deterministic resolution of ties suffices for existence. The learning
results quantify over every myopic resolution, including this one.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Model
open MeasureTheory

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    {T : ReducedTree S} (D : Model T Y)
    {α : Law (Selector T.support)} (a : S → Y → ℝ) (τ : ℝ)

def proposed (l : List (S × Y)) (ω : Menu T.support) (φ : Selector T.support) (s : S) :=
  prediction D.reward (post a l) s + bonus τ φ ω s

theorem feasible (l : List (S × Y)) (ω : Menu T.support) (φ : Selector T.support) :
    ∃ s, Maximizes T.support (D.proposed a τ l ω φ) ω s :=
  Finset.exists_max_image _ _ (T.support.menu_ne _ ω.property)

def pick (l : List (S × Y)) (d : Draw α Y) :=
  (D.feasible a τ l d.1 d.2.1.val).choose

def played (x : ℕ → Draw α Y) : ℕ → List (S × Y)
  | 0 => []
  | k+1 =>
    let l := played x k
    let s := D.pick a τ l (x k)
    l ++ [(s,(x k).2.2 s)]

def policy (x : ℕ → Draw α Y) (k : ℕ) :=
  D.pick a τ (D.played a τ x k) (x k)

theorem played_eq (x : ℕ → Draw α Y) (k : ℕ) :
    D.played a τ x k = record x (D.policy a τ x) k := by
  induction k with
  | zero => simp [played,record]
  | succ k ih =>
    rw [played]
    change D.played a τ x k ++ [realized x (D.policy a τ x) k] = _
    rw [ih,record,record,List.range_succ,List.map_append,List.map_singleton]

theorem myopic_policy (x : ℕ → Draw α Y) : D.Myopic a τ x (D.policy a τ x) := by
  intro k
  have hh := (D.feasible a τ (D.played a τ x k) (x k).1 (x k).2.1.val).choose_spec
  change Maximizes T.support (D.proposed a τ (D.played a τ x k) (x k).1 (x k).2.1.val)
    (x k).1 (D.policy a τ x k) at hh
  rw [played_eq] at hh
  exact hh

theorem played_known {x y : ℕ → Draw α Y} {k : ℕ} (h : ∀ i < k, x i = y i) :
    D.played a τ x k = D.played a τ y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [played,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),h k (Nat.lt_succ_self k)]

theorem no_lookahead {x y : ℕ → Draw α Y} {k : ℕ} (h : ∀ i < k, x i = y i)
    (hm : (x k).1 = (y k).1) (hz : (x k).2.1 = (y k).2.1) :
    D.policy a τ x k = D.policy a τ y k := by
  simp only [policy,pick,D.played_known a τ h,hm,hz]

theorem measurable_policy [MeasurableSpace (Draw α Y)] [MeasurableSingletonClass (Draw α Y)]
    [MeasurableSpace S] (k : ℕ) :
    Measurable (fun x : ℕ → Draw α Y => D.policy a τ x k) := by
  let trunc (x : ℕ → Draw α Y) (i : Fin (k+1)) := x i.val
  let extend (z : Fin (k+1) → Draw α Y) (i : ℕ) := if hi : i < k+1 then z ⟨i,hi⟩ else z 0
  have hm : Measurable trunc := Measurable.of_eval fun i => measurable_pi_apply i.val
  have he : (fun x : ℕ → Draw α Y => D.policy a τ x k) =
      (fun z => D.policy a τ (extend z) k) ∘ trunc := by
    funext x
    have hh (i : ℕ) (hi : i < k+1) : x i = extend (trunc x) i := by
      dsimp only [extend]
      rw [dite_eq_left hi]
    exact D.no_lookahead a τ (fun i hi => hh i (Nat.lt_succ_of_lt hi))
      (congrArg Prod.fst (hh k (Nat.lt_succ_self k)))
      (congrArg (fun d => d.2.1) (hh k (Nat.lt_succ_self k)))
  rw [he]
  exact Measurable.of_discrete.comp hm

end CQL.Bayesian.Model
