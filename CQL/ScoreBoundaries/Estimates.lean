module

public import CQL.ScoreBoundaries.Sampling
public import CQL.Equilibrium.Elementary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Persistent sampling of joint pairs at fixed sensitivity

The lower bound is obtained on a compact set of possible pre-menu scores.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace CQL.ScoreBoundaries
open OnlineWelfare

variable {Ω S : Type*} [Fintype S] [DecidableEq S] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {T : ReducedTree S} (X : Process T P)

def dates (m : Menu T.support) (s : S) (n : ℕ) (x : Ω) : Finset ℕ :=
  (Finset.range n).filter fun k => X.menu k x = m ∧ X.choice k x = s

theorem count_eq (m : Menu T.support) (s : S) (n : ℕ) (x : Ω) :
    ((dates X m s n x).card : ℝ) = ∑ k ∈ Finset.range n, observed X m s k x := by
  simp [dates, observed]

theorem lower_bound (T : ReducedTree S) (β : Sensitivity) (m : Menu T.support)
    {s : S} (hs : s ∈ m.val) {B : ℝ} (hb : 0 ≤ B) :
    ∃ b : ℝ, 0 < b ∧ ∀ v : Valuation S, ‖v‖ ≤ B →
      b ≤ (logitProfile T.support β v).val m s * T.parameters.mass m := by
  let f (v : Valuation S) := (logitProfile T.support β v).val m s * T.parameters.mass m
  have hc : Continuous f := by
    have hc₀ : Continuous (fun v : Valuation S => logitProfile T.support β v) :=
      (continuous_logitProfile_joint T.support).comp (continuous_id.prodMk (continuous_const (y := β)))
    exact ((continuous_apply s).comp ((continuous_apply m).comp
      (continuous_subtype_val.comp hc₀))).mul_const _
  obtain ⟨v, _, hmin⟩ := (isCompact_closedBall (0 : Valuation S) B).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self hb⟩ hc.continuousOn
  exact ⟨f v, mul_pos ((logit_pos_iff β v m.val s).2 hs) (T.parameters.mass_pos m),
    fun w hw => hmin (by simpa using hw : w ∈ Metric.closedBall (0 : Valuation S) B)⟩

private theorem divergence (r p : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hp : ∀ k, b ≤ p k)
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (r k - p k)) / (n:ℝ))
      atTop (𝓝 0)) : Tendsto (fun n => ∑ k ∈ Finset.range n, r k) atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < b/2 by positivity)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [h.eventually (Ioi_mem_nhds (show -(b/2) < 0 by linarith)),
    eventually_ge_atTop 1] with n hn hn₁
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn₁)
  have hlo : (n : ℝ) * b ≤ ∑ k ∈ Finset.range n, p k := by
    simpa using (Finset.sum_le_sum (s := Finset.range n) fun k _ => hp k)
  change -(b/2) < _ / (n : ℝ) at hn
  rw [lt_div_iff₀ hpos, Finset.sum_sub_distrib] at hn
  linarith

variable [IsProbabilityMeasure P]

theorem persistent (β : Sensitivity) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ᵐ x ∂P, ∀ k, X.profile k x = logitProfile T.support β (X.score k x))
    (hv : ∀ᵐ x ∂P, ∀ k, ‖X.score k x‖ ≤ B) :
    ∀ᵐ x ∂P, ∀ m : Menu T.support, ∀ s ∈ m.val,
      Tendsto (fun n => ((dates X m s n x).card : ℝ)) atTop atTop := by
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro s
  by_cases hs : s ∈ m.val
  · obtain ⟨b,hb',hle⟩ := lower_bound T β m hs hb
    let r := observed X m s
    have hM (k : ℕ) : P[(r k)^2 | X.H k] ≤ᵐ[P] fun _ => (1:ℝ) := by
      rw [← condExp_const (μ := P) (X.H.le k) (1 : ℝ)]
      exact condExp_mono (observed_lp X m s k).integrable_sq (integrable_const _) (.of_forall fun x => by
        change observed X m s k x ^ 2 ≤ 1
        unfold observed
        split <;> norm_num)
    filter_upwards [Probability.onlineInnovation_strongLaw X.H r (observed_next X m s)
      (observed_lp X m s) hM, hp, hv, ae_all_iff.mpr (conditional_pair X m s)]
      with x hi hx hu he _
    simp only [count_eq]
    refine divergence (fun k => r k x) (fun k => P[r k | X.H k] x) hb' ?_ hi.2
    intro k
    unfold r
    rw [he k, hx k]
    exact hle _ (hu k)
  · exact .of_forall fun _ h => (hs h).elim

end CQL.ScoreBoundaries
