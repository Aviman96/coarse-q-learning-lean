module

public import CQL.Math.TimeMesh
public import Mathlib.Order.Filter.AtTopBot.Finite

/-! Mesh displacement and equality of the real-time and sampled subsequential
limit sets. The only additional hypothesis is that successive grid states
approach each other. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL.TimeMesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (M : TimeMesh)

theorem affine_left_asymptotic (z : ℕ → E) (hj : Tendsto (fun n => dist (z (n+1)) (z n)) atTop (𝓝 0)) :
    Tendsto (fun t => dist (M.affine z t) (z (M.index t))) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (hj.comp M.tendsto_index)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨hl,hu⟩ := M.index_bounds ht
  exact M.dist_affine_left_le z ⟨hl,hu.le⟩

/-- Interpolation preserves the limit of a convergent sequence on every
unbounded positive mesh. Applied to chronological partial sums, this
includes fractional first and last terms in arbitrary noise tails. -/
theorem affine_tendsto_of_tendsto (p : ℕ → E) {l : E} (hp : Tendsto p atTop (𝓝 l)) :
    Tendsto (M.affine p) atTop (𝓝 l) := by
  have jump : Tendsto (fun n => dist (p (n+1)) (p n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,dist_self] using (hp.comp (tendsto_add_atTop_nat 1)).dist hp
  have left := M.affine_left_asymptotic p jump
  apply (hp.comp M.tendsto_index).congr_dist
  exact left.congr' (.of_forall fun _ => dist_comm _ _)

theorem affine_noise_tails (p : ℕ → E) {l : E} (hp : Tendsto p atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ u ≥ (0:ℝ), dist (M.affine p (t+u)) (M.affine p t) < ε := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (M.affine_tendsto_of_tendsto p hp) _ (half_pos hε))
  filter_upwards [eventually_ge_atTop b] with t ht u hu
  have both := add_lt_add (hb _ (ht.trans (le_add_of_nonneg_right hu))) (hb _ ht)
  apply (dist_triangle _ l _).trans_lt
  rw [dist_comm l (M.affine p t)]
  simpa only [add_halves] using both

theorem affine_limit_set_eq (z : ℕ → E) (hj : Tendsto (fun n => dist (z (n+1)) (z n)) atTop (𝓝 0)) :
    {p | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => M.affine z (t n)) atTop (𝓝 p)} =
    {p | ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (fun n => z (j n)) atTop (𝓝 p)} := by
  ext p
  constructor
  · rintro ⟨t,ht,hp⟩
    obtain ⟨j,hj',hm⟩ := strictMono_subseq_of_tendsto_atTop (M.tendsto_index.comp ht)
    have hn := hp.congr_dist ((M.affine_left_asymptotic z hj).comp ht)
    exact ⟨(M.index ∘ t) ∘ j,hm,hn.comp hj'.tendsto_atTop⟩
  · rintro ⟨j,hj',hp⟩
    refine ⟨M.time ∘ j, M.unbounded.comp hj'.tendsto_atTop, ?_⟩
    simpa only [Function.comp_apply,affine_time] using hp

/-- A mesh with vanishing length, bounded drift and convergent chronological
noise has vanishing increments in the space in which the Euler recursion holds. -/
theorem jumps_of_euler (a p : ℕ → E) (F : E → E) (hstep : Tendsto M.step atTop (𝓝 0))
    {l : E} (hp : Tendsto p atTop (𝓝 l)) {B : ℝ} (hb : ∀ᶠ n in atTop, ‖F (a n)‖ ≤ B)
    (ha : ∀ n, a (n+1)-a n = M.step n • F (a n) + (p (n+1)-p n)) :
    Tendsto (fun n => dist (a (n+1)) (a n)) atTop (𝓝 0) := by
  have drift : Tendsto (fun n => M.step n • F (a n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (show Tendsto (fun n => M.step n*B) atTop (𝓝 0) by simpa using hstep.mul_const B)
    filter_upwards [hb] with n hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (M.step_pos n)]
    exact mul_le_mul_of_nonneg_left hn (M.step_pos n).le
  have noise := (hp.comp (tendsto_add_atTop_nat 1)).sub hp
  have lim := (drift.add noise).norm
  simpa only [dist_eq_norm,ha,Function.comp_apply,sub_self,add_zero,norm_zero] using lim

end CQL.TimeMesh
