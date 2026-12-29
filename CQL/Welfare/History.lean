module

public import CQL.Dynamics.CompleteJointTrajectory
public import CQL.Dynamics.FrequencyFilter
public import CQL.Welfare.Accounting
public import CQL.Welfare.StatisticFlow
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Realized welfare along a complete orbit

24 December, Appendix F.2, proof lines 6215–6235, display (F.4). The forcing
may be signed. Compactness bounds both the statistic and the instantaneous
expected reward. The infinite integral is absolutely integrable.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology

namespace CQL

/-- Duhamel's formula on the infinite past, with separate uniform bounds on
the observable and forcing. The endpoint at zero has Lebesgue measure zero. -/
theorem relaxation_history {H W : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t, HasDerivAt H (W t - H t) t) (hW : Continuous W)
    (hH : ∀ t, ‖H t‖ ≤ a) (hB : ∀ t, ‖W t‖ ≤ b) (t : ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * W (t - u)) (Ioi 0) ∧
    H t = ∫ u in Ioi (0 : ℝ), Real.exp (-u) * W (t - u) := by
  let f (u : ℝ) := Real.exp (-u) * W (t - u)
  have hc : Continuous f :=
    (continuous_id.neg.rexp).mul (hW.comp (continuous_const.sub continuous_id))
  have hi : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).mul_const b)
      hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
  refine ⟨hi, ?_⟩
  have ht : Tendsto (fun h => Real.exp (-h) * H (t - h)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun h : ℝ => Real.exp (-h) * a) atTop (𝓝 0)
      by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const a)
    exact Eventually.of_forall fun h => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hH _) (Real.exp_pos _).le
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hi (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)
  refine tendsto_nhds_unique ?_ hlim
  have hsub : Tendsto (fun h => H t - Real.exp (-h) * H (t - h)) atTop (𝓝 (H t)) :=
    by simpa only [sub_zero] using (tendsto_const_nhds (x := H t)).sub ht
  apply hsub.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
  have he := relaxation_integral_eq (x := H) (f := W) (a := t-h) (b := t)
    (fun s _ => (hd s).hasDerivWithinAt) hW.continuousOn
    (t := t) ⟨sub_le_self t hh, le_rfl⟩
  rw [sub_sub_cancel] at he
  have hchange := intervalIntegral.integral_comp_sub_left (a := 0) (b := h)
    (fun s => Real.exp (-(t - s)) * W s) t
  simp only [sub_sub_cancel, sub_zero] at hchange
  change H t - Real.exp (-h) * H (t - h) = ∫ u in (0 : ℝ)..h, Real.exp (-u) * W (t-u)
  rw [hchange]
  exact sub_eq_of_eq_add' he

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {L : Set (Valuation S × Valuation S)}

/-- The actual history formula (F.4), at every phase of any complete joint
trajectory contained in a compact set. -/
theorem IsJointTrajectoryOn.welfare_history {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z univ) (hL : IsCompact L) (hzL : ∀ t, z t ∈ L) (t : ℝ) :
    IntegrableOn (fun u => Real.exp (-u) * expectedWelfare T β (z (t - u))) (Ioi 0) ∧
    welfareStatistic (z t) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * expectedWelfare T β (z (t - u)) := by
  obtain ⟨a, ha⟩ := hL.exists_bound_of_continuousOn continuous_welfareStatistic.continuousOn
  obtain ⟨b, hb⟩ := hL.exists_bound_of_continuousOn (continuous_expectedWelfare T β).continuousOn
  exact relaxation_history (H := welfareStatistic ∘ z) (W := expectedWelfare T β ∘ z)
    hz.hasDerivAt_welfareStatistic (continuousOn_univ.mp hz.continuousOn_expectedWelfare)
    (fun s => ha _ (hzL s)) (fun s => hb _ (hzL s)) t

/-- At every limit point there is such a complete trajectory, without a prior
choice of phase or any assumption of a unique limit. -/
theorem exists_complete_welfare_history (hL : IsCompact L) (hD : L ⊆ jointStateDomain S)
    (hInv : ∀ t ≥ 0, jointFlow T β t '' L = L) {p : Valuation S × Valuation S} (hp : p ∈ L) :
    ∃ z : ℝ → Valuation S × Valuation S, z 0 = p ∧ (∀ t, z t ∈ L) ∧
      IsJointTrajectoryOn T β z univ ∧
      ∀ t, IntegrableOn (fun u => Real.exp (-u) * expectedWelfare T β (z (t - u))) (Ioi 0) ∧
        welfareStatistic (z t) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) * expectedWelfare T β (z (t - u)) := by
  obtain ⟨z, h0, hzL, hz⟩ := exists_complete_joint_trajectory hD hInv hp
  exact ⟨z, h0, hzL, hz, hz.welfare_history hL hzL⟩

end CQL
