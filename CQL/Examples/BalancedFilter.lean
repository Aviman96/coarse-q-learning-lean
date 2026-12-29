module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Periodic solutions of the forced scalar filter

December 24, Appendix I.1, physical p. 150, lines 9533–9535.
The period of the forcing gives a return condition determining the
initial value. Any two bounded complete solutions agree, including
periodic solutions with possibly different periods.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Filter MeasureTheory Real Set
open scoped Topology

variable {F y z : ℝ → ℝ} {T : ℝ}

private theorem factor (hy : ∀ t, HasDerivAt y (F t - y t) t)
    (hz : ∀ t, HasDerivAt z (F t - z t) t) (t s : ℝ) :
    exp t * (y t - z t) = exp s * (y s - z s) := by
  let D := fun u => exp u * (y u - z u)
  have hd (u : ℝ) : HasDerivAt D 0 u := by
    convert (hasDerivAt_id' u).exp.mul ((hy u).sub (hz u)) using 1
    rw [Pi.sub_apply]
    ring
  exact is_const_of_deriv_eq_zero (f := D) (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s

theorem filter_unique (hy : ∀ t, HasDerivAt y (F t - y t) t)
    (hz : ∀ t, HasDerivAt z (F t - z t) t)
    (py : ∃ T > (0 : ℝ), Function.Periodic y T)
    (pz : ∃ T > (0 : ℝ), Function.Periodic z T) : y = z := by
  obtain ⟨P,hP,hp⟩ := py
  obtain ⟨Q,hQ,hq⟩ := pz
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  obtain ⟨A,ha⟩ := (hp.compact_of_continuous hP.ne' cy).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  obtain ⟨B,hb⟩ := (hq.compact_of_continuous hQ.ne' cz).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  funext t
  have he : Tendsto (fun _ : ℝ => exp t * (y t - z t)) atBot (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (show Tendsto (fun u : ℝ => exp u * (A+B)) atBot (𝓝 0) by
      simpa using tendsto_exp_atBot.mul_const (A+B))
    filter_upwards with u
    rw [factor hy hz t u,norm_mul,Real.norm_of_nonneg (exp_pos u).le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (ha _ (mem_range_self u)) (hb _ (mem_range_self u)))) (exp_pos u).le
  have hd : exp t * (y t - z t) = 0 := tendsto_nhds_unique tendsto_const_nhds he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (exp_pos t).ne')

/-- The filter has a solution of the given positive period and every
periodic solution of the same equation is equal to it. -/
theorem periodic_filter (hF : Continuous F) (hT : 0 < T) (hp : Function.Periodic F T) :
    ∃ y : ℝ → ℝ, Function.Periodic y T ∧ (∀ t, HasDerivAt y (F t - y t) t) ∧
      ∀ z : ℝ → ℝ, (∃ P > (0 : ℝ), Function.Periodic z P) →
        (∀ t, HasDerivAt z (F t - z t) t) → z = y := by
  let G := fun u => exp u * F u
  let I := fun t => ∫ u in (0 : ℝ)..t, G u
  let a := I T / (exp T - 1)
  let y := fun t => exp (-t) * (a + I t)
  have hc : Continuous G := continuous_exp.mul hF
  have hi (t : ℝ) : HasDerivAt I (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd (t : ℝ) : HasDerivAt y (F t - y t) t := by
    convert (hasDerivAt_id' t).neg.exp.mul ((hi t).const_add a) using 1
    change F t - exp (-t) * (a + I t) =
      exp (-t) * -1 * (a + I t) + exp (-t) * (exp t * F t)
    rw [← mul_assoc (exp (-t)) (exp t),← exp_add,neg_add_cancel,exp_zero]
    ring
  have hret : y T = y 0 := by
    have hi0 : I 0 = 0 := by simp [I]
    have hne : exp T - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hT)).ne'
    have h : a * (exp T - 1) = I T := div_mul_cancel₀ _ hne
    unfold y
    rw [hi0,neg_zero,exp_zero,one_mul,add_zero,exp_neg,← h]
    field_simp
    ring
  have hs (t : ℝ) : HasDerivAt (fun u => y (u+T)) (F t - y (t+T)) t := by
    simpa [Function.comp_def,hp t] using (hd (t+T)).comp t ((hasDerivAt_id' t).add_const T)
  have hper : Function.Periodic y T := by
    intro t
    have he := factor hs hd t 0
    simp only [zero_add,hret,sub_self,mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (exp_pos t).ne')
  exact ⟨y,hper,hd,fun z hz hdz => filter_unique hdz hd hz ⟨T,hT,hper⟩⟩

end CQL.Examples.BalancedExample
