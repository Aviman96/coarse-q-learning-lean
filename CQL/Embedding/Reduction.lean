module

public import CQL.Embedding.Fields
public import CQL.Dynamics.SufficientCoordinates
public import CQL.Dynamics.FrequencyFilter
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projection of trajectories onto the original classes

December 24, lines 5536–5553. The projection of a normalized trajectory
requires no change of clock. For the asynchronous field, both sufficient
statistics must be divided by the current total frequency of the core.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Embedding
open Cycling

abbrev Pair (S : Type*) := Valuation S × Valuation S

variable {k : ℕ} {p : Table k} {β : Sensitivity} {I : Set ℝ} {t : ℝ}
  {v : ℝ → Valuation (Labels k)} {w z : ℝ → Pair (Labels k)}

/-- The sum z in E.3. -/
def total (x : Valuation (Labels k)) := ∑ s : Classes, x (.inl s)

theorem total_pos {x : Valuation (Labels k)} (hx : x ∈ positiveSimplex (Labels k)) :
    0 < total x :=
  Finset.sum_pos (fun _ _ => hx.1 _) Finset.univ_nonempty

def projectJoint (z : Pair (Labels k)) : Pair Classes :=
  (left z.1, fun s => z.2 (.inl s) / total z.2)

def projectSufficient (w : Pair (Labels k)) : Pair Classes :=
  (fun s => w.1 (.inl s) / total w.1, fun s => w.2 (.inl s) / total w.1)

theorem projectSimplex {x : Valuation (Labels k)} (hx : x ∈ positiveSimplex (Labels k)) :
    (fun s => x (.inl s) / total x) ∈ positiveSimplex Classes :=
  ⟨fun _ => div_pos (hx.1 _) (total_pos hx), by
    rw [← Finset.sum_div]; exact div_self (total_pos hx).ne'⟩

theorem projectSufficient_value {q : Pair (Labels k)}
    (hq : q ∈ sufficientStateDomain (Labels k)) :
    (projectSufficient q).2 / (projectSufficient q).1 = left (q.2 / q.1) := by
  funext s
  exact div_div_div_cancel_right₀ (total_pos hq.1).ne' _ _

theorem project_commutes (q : Pair (Labels k)) :
    jointToSufficient (projectJoint q) = projectSufficient (jointToSufficient q) := by
  refine Prod.ext rfl (funext fun s => ?_)
  exact div_mul_eq_mul_div _ _ _

theorem normalized_projection (hv : IsNormalizedTrajectoryOn (enlarged p) β v I) :
    IsNormalizedTrajectoryOn (core p).tree β (left ∘ v) I := by
  intro u hu
  change HasDerivWithinAt (left ∘ v) (normalizedDrift (core p).tree β (left (v u))) I u
  rw [← normalized_left]
  exact hasDerivWithinAt_pi.mpr fun s => hasDerivWithinAt_pi.mp (hv u hu) (.inl s)

theorem normalized_extra (hv : IsNormalizedTrajectoryOn (enlarged p) β v I) (ht : t ∈ I)
    (j : Fin k) :
    HasDerivWithinAt (fun u => v u (.inr j)) (prize p j - v t (.inr j)) I t := by
  rw [← normalized_solo p β]
  exact hasDerivWithinAt_pi.mp (hv t ht) (.inr j)

theorem total_deriv (hz : IsJointTrajectoryOn (enlarged p) β z I) (ht : t ∈ I) :
    HasDerivWithinAt (fun u => total (z u).2) (mass p - total (z t).2) I t := by
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun s : Classes => fun _ =>
    (jointTrajectory_deriv_coords hz.2 ht (.inl s)).2)
  simpa only [total, propensity_left, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_propensity, mul_one] using hd

private theorem ratio_deriv {x z : ℝ → ℝ} {b h : ℝ}
    (hx : HasDerivWithinAt x (h * b - x t) I t)
    (hz : HasDerivWithinAt z (h - z t) I t) (hpos : 0 < z t) :
    HasDerivWithinAt (fun u => x u / z u) (h / z t * (b - x t / z t)) I t := by
  apply (hx.div hz hpos.ne').congr_deriv
  field_simp
  ring

/-- Both displayed sufficient-statistic equations on an arbitrary time set. -/
theorem sufficient_projection (hw : IsSufficientTrajectoryOn (enlarged p) β w I)
    (ht : t ∈ I) :
    HasDerivWithinAt (projectSufficient ∘ w)
      ((mass p / total (w t).1) • sufficientDrift (core p).tree β (projectSufficient (w t))) I t := by
  have hd : HasDerivWithinAt (fun u => total (w u).1) (mass p - total (w t).1) I t :=
    total_deriv hw.toJoint ht
  have hp := total_pos (hw.1 ht).1
  unfold sufficientDrift
  rw [projectSufficient_value (hw.1 ht)]
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro s
    apply ratio_deriv _ hd hp
    rw [← propensity_left]
    exact hasDerivWithinAt_pi.mp (hasFDerivAt_fst.comp_hasDerivWithinAt t (hw.2 t ht)) (.inl s)
  · apply hasDerivWithinAt_pi.mpr
    intro s
    apply ratio_deriv _ hd hp
    rw [← reward_left]
    exact hasDerivWithinAt_pi.mp (hasFDerivAt_snd.comp_hasDerivWithinAt t (hw.2 t ht)) (.inl s)

theorem relaxation_formula {x : ℝ → ℝ} {c : ℝ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (c - x t) (Ici 0) t)
    (ht : 0 ≤ t) : x t = c + Real.exp (-t) * (x 0 - c) := by
  have h' (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt (fun i => x i - c)
      (0 - (x u - c)) (Icc 0 t) u := by
    apply (((h u hu.1).mono Icc_subset_Ici_self).sub_const c).congr_deriv
    ring
  have h'' := relaxation_integral_eq (f := fun _ => 0) h' continuousOn_const (right_mem_Icc.mpr ht)
  simpa [sub_eq_iff_eq_add', add_comm] using h''

theorem relaxation_limit {x : ℝ → ℝ} {c : ℝ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (c - x t) (Ici 0) t) :
    Tendsto x atTop (𝓝 c) := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (x 0 - c)).const_add c
  rw [zero_mul, add_zero] at ht
  exact ht.congr' ((eventually_ge_atTop 0).mono fun _ hu => (relaxation_formula h hu).symm)

theorem normalized_extra_limit (hv : IsNormalizedTrajectoryOn (enlarged p) β v (Ici 0))
    (j : Fin k) : Tendsto (fun u => v u (.inr j)) atTop (𝓝 (prize p j)) :=
  relaxation_limit fun _ ht => normalized_extra hv ht j

theorem total_limit (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) :
    Tendsto (fun u => total (z u).2) atTop (𝓝 (mass p)) :=
  relaxation_limit fun _ ht => total_deriv hz ht

theorem rate_limit (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) :
    Tendsto (fun u => mass p / total (z u).2) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := mass p)).div (total_limit hz) (mass_pos p).ne'
  rw [div_self (mass_pos p).ne'] at h
  exact h

theorem joint_extra_limits (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) (j : Fin k) :
    Tendsto (fun u => (z u).2 (.inr j)) atTop (𝓝 (weight p j)) ∧
    Tendsto (fun u => (z u).1 (.inr j)) atTop (𝓝 (prize p j)) := by
  have hx : Tendsto (fun u => (z u).2 (.inr j)) atTop (𝓝 (weight p j)) := by
    apply relaxation_limit
    intro t ht
    simpa only [propensity_solo] using (jointTrajectory_deriv_coords hz.2 ht (.inr j)).2
  have hy : Tendsto (fun u => (z u).2 (.inr j) * (z u).1 (.inr j)) atTop
      (𝓝 (weight p j * prize p j)) := by
    apply relaxation_limit
    intro t ht
    rw [← reward_solo p β ((z t).2 * (z t).1 / (z t).2)]
    exact hasDerivWithinAt_pi.mp (hasFDerivAt_snd.comp_hasDerivWithinAt t
      (hz.toSufficient.2 t ht)) (.inr j)
  have he := hy.div hx (weight_pos p j).ne'
  rw [mul_div_cancel_left₀ _ (weight_pos p j).ne'] at he
  exact ⟨hx, he.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
    mul_div_cancel_left₀ _ ((hz.1 ht).2.1 _).ne')⟩

end CQL.Embedding
