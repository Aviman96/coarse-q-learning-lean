module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FunProp

/-! Increasing time meshes and the affine path through the actual sampling dates.
The half-open index is used to define the path. At a common endpoint both
closed-interval formulas take the same prescribed value. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL

/-- A time mesh starting at zero, with finitely many dates before each finite time. -/
structure TimeMesh where
  time : ℕ → ℝ
  initial : time 0 = 0
  strict : StrictMono time
  unbounded : Tendsto time atTop atTop

namespace TimeMesh
variable (M : TimeMesh)

def step (n : ℕ) : ℝ := M.time (n+1) - M.time n

theorem step_pos (n : ℕ) : 0 < M.step n := sub_pos.mpr (M.strict (Nat.lt_succ_self n))

theorem time_nonneg (n : ℕ) : 0 ≤ M.time n := M.initial ▸ M.strict.monotone (Nat.zero_le n)

/-- Index of the date at or immediately before a real, nonnegative clock time. -/
def index (t : ℝ) : ℕ :=
  if h : M.time 0 ≤ t then (M.unbounded.exists_le_lt_succ h).choose else 0

theorem index_bounds {t : ℝ} (ht : 0 ≤ t) : M.time (M.index t) ≤ t ∧ t < M.time (M.index t + 1) := by
  have h : M.time 0 ≤ t := M.initial ▸ ht
  simpa only [index,dite_eq_left h] using (M.unbounded.exists_le_lt_succ h).choose_spec.2

theorem index_eq {n : ℕ} {t : ℝ} (hl : M.time n ≤ t) (hu : t < M.time (n+1)) : M.index t = n := by
  obtain ⟨ha,hb⟩ := M.index_bounds ((M.time_nonneg n).trans hl)
  apply le_antisymm
  · exact Nat.le_of_lt_succ (M.strict.lt_iff_lt.mp (ha.trans_lt hu))
  · exact Nat.le_of_lt_succ (M.strict.lt_iff_lt.mp (hl.trans_lt hb))

theorem index_time (n : ℕ) : M.index (M.time n) = n := M.index_eq le_rfl (M.strict (Nat.lt_succ_self n))

theorem index_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : M.index a ≤ M.index b := by
  exact Nat.le_of_lt_succ (M.strict.lt_iff_lt.mp
    (((M.index_bounds ha).1.trans hab).trans_lt (M.index_bounds (ha.trans hab)).2))

theorem tendsto_index : Tendsto M.index atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (M.time n)] with t ht
  exact M.index_time n ▸ M.index_mono (M.time_nonneg n) ht

theorem fraction_mem {n : ℕ} {t : ℝ} (ht : t ∈ Icc (M.time n) (M.time (n+1))) :
    (t - M.time n) / M.step n ∈ Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) (M.step_pos n).le,
    (div_le_one (M.step_pos n)).mpr (sub_le_sub_right ht.2 _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affine (z : ℕ → E) (t : ℝ) : E :=
  let n := M.index t
  z n + ((t - M.time n) / M.step n) • (z (n+1) - z n)

theorem affine_time (z : ℕ → E) (n : ℕ) : M.affine z (M.time n) = z n := by
  simp [affine,M.index_time]

theorem affine_on (z : ℕ → E) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (M.time n) (M.time (n+1))) :
    M.affine z t = z n + ((t - M.time n)/M.step n) • (z (n+1)-z n) := by
  rcases ht.2.eq_or_lt with rfl | hu
  · rw [M.affine_time]
    change z (n+1) = z n + (M.step n / M.step n) • (z (n+1)-z n)
    simp [(M.step_pos n).ne']
  · simp only [affine, M.index_eq ht.1 hu]

theorem affine_mem {K : Set E} (hK : Convex ℝ K) {z : ℕ → E} {n : ℕ}
    (hz : z n ∈ K) (hz' : z (n+1) ∈ K) {t : ℝ} (ht : t ∈ Icc (M.time n) (M.time (n+1))) :
    M.affine z t ∈ K := by
  rw [M.affine_on z n ht]
  exact hK.add_smul_sub_mem hz hz' (M.fraction_mem ht)

theorem dist_affine_left_le (z : ℕ → E) {n : ℕ} {t : ℝ} (ht : t ∈ Icc (M.time n) (M.time (n+1))) :
    dist (M.affine z t) (z n) ≤ dist (z (n+1)) (z n) := by
  rw [M.affine_on z n ht, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (M.fraction_mem ht).1, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (M.fraction_mem ht).2

theorem continuousOn_affine (z : ℕ → E) : ContinuousOn (M.affine z) (Ici 0) := by
  let J (n : ℕ) := Icc (M.time n) (M.time (n+1))
  have locally : LocallyFinite J := by
    intro t
    obtain ⟨n,hn⟩ := (M.unbounded.eventually_gt_atTop (t+1)).exists
    refine ⟨Iio (t+1), Iio_mem_nhds (lt_add_one t), (Set.finite_lt_nat n).subset ?_⟩
    intro i hi
    obtain ⟨u,hu,ht⟩ := hi
    exact M.strict.lt_iff_lt.mp (hu.1.trans_lt (ht.trans hn))
  have cover : ⋃ i, J i = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Ici]
    constructor
    · rintro ⟨i,hi⟩; exact (M.time_nonneg i).trans hi.1
    · intro ht
      obtain ⟨hl,hu⟩ := M.index_bounds ht
      exact ⟨_,hl,hu.le⟩
  rw [← cover]
  apply locally.continuousOn_iUnion (fun _ => isClosed_Icc)
  intro n
  exact (show Continuous (fun t => z n + ((t - M.time n)/M.step n) • (z (n+1)-z n)) by fun_prop).continuousOn.congr
    (fun t ht => M.affine_on z n ht)

end TimeMesh
end CQL
