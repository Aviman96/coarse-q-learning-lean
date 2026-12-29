module

public import CQL.Dynamics.TwoMenuMinimum
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative estimates for two-menu chain sets

December C.6, lines 4053–4099. Replace the shared coordinates by their
affine values at the current mean, leaving all other labels unchanged.
The resulting displacement in the product norm is bounded by the total
gap. Only a compact-set Lipschitz bound is needed.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.TwoMenuHistory

variable {S : Type*} [Fintype S] [DecidableEq S]
local notation "E" => Valuation S × Valuation S
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  (F : TwoMenuHistory T β K) {p q : Valuation S × Valuation S} {i : S}

def total (z : E) : ℝ := ∑ i ∈ F.form.I, F.gap i z
def loss (z : E) : ℝ := ∑ i ∈ F.form.I, F.gain i z * F.gap i z
def correction (z : E) : ℝ := ∑ i ∈ F.form.I, F.slope i z

theorem cont_total : ContinuousOn F.total K :=
  continuousOn_finsetSum F.form.I (fun i _ => F.cont_gap i)

theorem cont_correction : ContinuousOn F.correction K :=
  continuousOn_finsetSum F.form.I (fun i _ => F.cont_slope i)

theorem total_nonneg (hp : p ∈ K) : 0 ≤ F.total p :=
  Finset.sum_nonneg fun _ hi => F.gap_nonneg hi hp

theorem total_zero (hp : p ∈ K) :
    F.total p = 0 ↔ ∀ i ∈ F.form.I, F.gap i p = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun _ hi => F.gap_nonneg hi hp

theorem correction_zero (hp : p ∈ K) (he : F.total p = 0) : F.correction p = 0 :=
  Finset.sum_eq_zero fun i hi => F.slope_eq_zero hi hp ((F.total_zero hp).mp he i hi)

theorem rate_total :
    F.flow.HasRate F.total (fun z => F.correction z * F.meanRate z - F.loss z) := by
  intro z hz t
  have hd := HasDerivAt.fun_sum (u := F.form.I) (A := fun i s => F.gap i (F.flow.orbit z s))
    (A' := fun i => F.slope i (F.flow.orbit z t) * F.meanRate (F.flow.orbit z t) -
      F.gain i (F.flow.orbit z t) * F.gap i (F.flow.orbit z t))
    (fun _ hi => F.rate_gap hi z hz t)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hd
  exact hd

theorem loss_bound : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ K, k * F.total z ≤ F.loss z := by
  choose v hv hmin using fun i => F.flow.compact.exists_isMinOn F.flow.nonempty (F.cont_gain i)
  obtain ⟨j,_,hj⟩ := F.form.I.exists_min_image (fun i => F.gain i (v i)) F.form.ne
  refine ⟨F.gain j (v j),F.gain_pos _ (hv j),fun z hz => ?_⟩
  unfold total loss
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    ((hj i hi).trans (hmin i hz)) (F.gap_nonneg hi hz)

private def projected (z : E) (i : S) : ℝ :=
  if i ∈ F.form.I then F.affine (F.mean z) i else z.1 i

private theorem cont_projected : ContinuousOn F.projected K := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i ∈ F.form.I
  · simp only [projected, ite_eq_left hi, affine]
    exact continuousOn_const.add (continuousOn_const.mul F.cont_mean)
  · simp only [projected, ite_eq_right hi]
    fun_prop

private theorem projected_signal (z : E) : F.signal (F.projected z) = F.scalar (F.mean z) := by
  unfold scalar signal
  apply congrArg F.form.Q
  exact Finset.sum_congr rfl fun i hi => by simp only [projected, ite_eq_left hi]

private theorem projected_dist (hp : p ∈ K) : dist p.1 (F.projected p) ≤ F.total p := by
  apply (dist_pi_le_iff (F.total_nonneg hp)).mpr
  intro i
  by_cases hi : i ∈ F.form.I
  · rw [Real.dist_eq, show p.1 i - F.projected p i = F.gap i p by
      simp only [projected, ite_eq_left hi, affine, gap]; ring,
      abs_of_nonneg (F.gap_nonneg hi hp)]
    exact Finset.single_le_sum (f := fun j => F.gap j p)
      (fun _ hj => F.gap_nonneg hj hp) hi
  · simpa only [projected, ite_eq_right hi, dist_self] using F.total_nonneg hp

/-- Only the positive part of the mean derivative must be controlled. -/
theorem mean_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ K, F.meanRate z ≤ L * F.total z := by
  have hc := (F.flow.compact.image continuous_fst).union
    (F.flow.compact.image_of_continuousOn F.cont_projected)
  obtain ⟨C,hC⟩ := F.smooth_signal.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨q,hq,hmax⟩ := F.flow.compact.exists_isMaxOn F.flow.nonempty F.cont_speed
  refine ⟨F.speed q * C,mul_nonneg (F.speed_pos hq).le C.coe_nonneg,fun z hz => ?_⟩
  have h := hC.dist_le_mul z.1 (Or.inl (mem_image_of_mem _ hz)) (F.projected z)
    (Or.inr (mem_image_of_mem _ hz))
  rw [Real.dist_eq, F.projected_signal] at h
  have h' : F.mix z - F.mean z ≤ (C:ℝ) * F.total z := by
    refine le_trans (sub_le_sub_left (F.scalar_le_mean hz) _) ?_
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_left (F.projected_dist hz) C.coe_nonneg))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h' (F.speed_pos hz).le).trans
    (mul_le_mul_of_nonneg_right (hmax hz) (mul_nonneg C.coe_nonneg (F.total_nonneg hz)))

end CQL.TwoMenuHistory
