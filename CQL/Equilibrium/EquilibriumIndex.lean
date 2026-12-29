module

public import CQL.Math.RegularIndex
public import CQL.Equilibrium.RegularFibers
public import CQL.Equilibrium.RegularOutside

/-!
# Signed count and parity of an entirely regular SVE fiber

The map is the valuation minus its assessment. Neither strict payoff
intervals nor a positive sensitivity are required. The index assertion
here concerns regular fibers, not the slice of a specified component.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open CQL.Orientation Set
open scoped ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

def residual (v : Valuation S) : Valuation S := v - assessment T β v

def orientationDet (v : Valuation S) : ℝ :=
  LinearMap.det (1 - (fderiv ℝ (assessment T β) v).toLinearMap)

def orientationSign (v : Valuation S) : ℝ := if 0 < orientationDet T β v then 1 else -1

theorem residual_smooth : ContDiff ℝ ∞ (residual T β) :=
  contDiff_id.sub (contDiff_assessment T β)

theorem residual_bound : ∃ B, ∀ v, ‖v - residual T β v‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_payoffBox T).exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := payoffBox T))
  exact ⟨B, fun v => by
    rw [residual, sub_sub_cancel]
    exact hB _ (assessment_mem_payoffBox T β v)⟩

theorem zeros_residual : zeros (residual T β) = sveSet T β := by
  ext x
  exact sub_eq_zero

theorem residual_jac (v : Valuation S) : jac (residual T β) v = orientationDet T β v := by
  change (fderiv ℝ (id - assessment T β) v).det = _
  rw [fderiv_sub differentiableAt_id ((contDiff_assessment T β).differentiable (by simp) v),
    fderiv_id]
  rfl

theorem orientation_ne {v : Valuation S} (h : RegularAt T β v) :
    orientationDet T β v ≠ 0 := by
  let L := normalizedJacobian T β v
  have he : orientationDet T β v = LinearMap.det (-L) := by
    change LinearMap.det (1 - (fderiv ℝ (assessment T β) v).toLinearMap) =
      LinearMap.det (-((fderiv ℝ (assessment T β) v).toLinearMap - 1))
    rw [neg_sub]
  have hk : LinearMap.ker (-L) = LinearMap.ker L := by
    ext x
    simp [LinearMap.mem_ker]
  rw [he]
  intro hz
  have hn := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
  rw [hk] at hn
  exact h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)

theorem nonsingular_residual (h : Regular T β) :
    ∀ x ∈ zeros (residual T β), jac (residual T β) x ≠ 0 := by
  rw [zeros_residual]
  intro x hx
  rw [residual_jac]
  exact orientation_ne T β (h x hx)

theorem signed_sum [Fintype ↥(sveSet T β)] (h : Regular T β) :
    ∑ v : ↥(sveSet T β), orientationSign T β v = 1 := by
  have hf := zeros_finite (residual_smooth T β) (residual_bound T β).choose_spec
    (nonsingular_residual T β h)
  let _ := hf.fintype
  let e : ↥(zeros (residual T β)) ≃ ↥(sveSet T β) :=
    ⟨fun v => ⟨v.val, sub_eq_zero.mp v.property⟩,
      fun v => ⟨v.val, sub_eq_zero.mpr v.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e (fun x : ↥(sveSet T β) => orientationSign T β x)]
  refine Eq.trans (Finset.sum_congr rfl ?_) (sum_sign (residual_smooth T β)
    (residual_bound T β).choose_spec (nonsingular_residual T β h))
  intro i _
  rw [Orientation.sign, residual_jac]
  rfl

theorem odd_count (h : Regular T β) : Odd (sveSet T β).ncard := by
  rw [← zeros_residual]
  exact odd_zeros (residual_smooth T β) (residual_bound T β).choose_spec
    (nonsingular_residual T β h)

theorem positive_witness (h : Regular T β) :
    ∃ v, IsSVE T β v ∧ 0 < orientationDet T β v := by
  let _ := (finite_of_regular T h).fintype
  by_contra hn
  have hh : ∑ v : ↥(sveSet T β), orientationSign T β v ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [orientationSign, ite_eq_right (fun hp => hn ⟨i, i.property, hp⟩)]
    norm_num
  rw [signed_sum T β h] at hh
  exact one_pos.not_ge hh

theorem regular_of_hyperbolic
    (h : ∀ v, IsSVE T β v → HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v))) :
    Regular T β :=
  fun _ hv => ExpTangent.det_ne_of_hyperbolic _ (h _ hv)

end CQL.Regularity
