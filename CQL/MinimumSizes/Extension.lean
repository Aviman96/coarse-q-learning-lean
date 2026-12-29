module

public import CQL.Dynamics.NormalizedChainSets
import Mathlib.Tactic.Linarith

/-!
# A complete normalized trajectory from equality invariance

Adapt the joint construction in CQL.Dynamics.CompleteJointTrajectory.
Only forward maps are evaluated, even at negative dates.
-/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}

theorem complete_normalized {L : Set (Valuation S)}
    (hInv : ∀ t ≥ 0, normalizedFlow T β t '' L = L)
    {p : Valuation S} (hp : p ∈ L) :
    ∃ z : ℝ → Valuation S, z 0 = p ∧ (∀ t, z t ∈ L) ∧
      IsNormalizedTrajectoryOn T β z univ := by
  classical
  have step (x : L) : ∃ y : L, normalizedFlow T β 1 y.val = x.val := by
    have hx : x.val ∈ normalizedFlow T β 1 '' L := (hInv 1 zero_le_one).symm ▸ x.property
    obtain ⟨y, hy, he⟩ := hx
    exact ⟨⟨y, hy⟩, he⟩
  choose prev hprev using step
  let q : ℕ → L := fun n => prev^[n] ⟨p, hp⟩
  have hq (n : ℕ) : normalizedFlow T β 1 (q (n+1)).val = (q n).val := by
    simp only [q, Function.iterate_succ_apply', hprev]
  let path (n : ℕ) (t : ℝ) := normalizedFlow T β (t + n) (q n).val
  have agree (t : ℝ) (n m : ℕ) (ht : 0 ≤ t + n) (hle : n ≤ m) :
      path m t = path n t := by
    induction m, hle using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      have hk : 0 ≤ t + k := ht.trans (add_le_add_right (by exact_mod_cast hnk) t)
      dsimp only [path] at ih ⊢
      rw [Nat.cast_succ, ← add_assoc,
        normalizedFlow_add T β (q (k+1)).val hk zero_le_one, hq, ih]
  have early (t : ℝ) : ∃ n : ℕ, 0 < t + n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    exact ⟨n, by linarith⟩
  choose N hN using early
  let z (t : ℝ) := path (N t) t
  have hz (t : ℝ) (n : ℕ) (ht : 0 ≤ t + n) : z t = path n t :=
    (agree t (N t) (max (N t) n) (hN t).le (le_max_left _ _)).symm.trans
      (agree t n (max (N t) n) ht (le_max_right _ _))
  have hzL (t : ℝ) : z t ∈ L := by
    rw [← hInv (t + N t) (hN t).le]
    exact ⟨(q (N t)).val, (q (N t)).property, rfl⟩
  refine ⟨z, ?_, hzL, fun t _ => ?_⟩
  · rw [hz 0 0 (by simp)]
    simp only [path, Nat.cast_zero, add_zero, normalizedFlow_zero T β (q 0).val]
    rfl
  · let n := N t
    have ht : 0 < t + n := hN t
    have hlocal : z =ᶠ[𝓝 t] path n := by
      filter_upwards [lt_mem_nhds (show -(n : ℝ) < t by linarith)] with u hu
      exact hz u n (by linarith)
    have hder := ((normalizedFlow_trajectory T β (q n).val) (t + n)
      ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hd : HasDerivAt (path n) (normalizedDrift T β (path n t)) t := by
      simpa only [one_smul, Function.comp_def, path] using
        hder.scomp t ((hasDerivAt_id' t).add_const (n : ℝ))
    rw [hz t n ht.le]
    exact (hd.congr_of_eventuallyEq hlocal).hasDerivWithinAt

end CQL.MinimumSizes
