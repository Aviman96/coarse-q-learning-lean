module

public import CQL.ScoreBoundaries.Recovery

/-!
# Recovery of the efficient ranking by within-menu learning

The prior and sensitivity are fixed for the almost-sure inner limit.
Persistent sampling follows from the actual conditional laws.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label OnlineWelfare

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (X : Process Mixed.tree P) (β : Sensitivity) (κ : Prior Label) (v : Valuation Label)

structure Reweights : Prop where
  deterministic : X.DeterministicRewards
  policy : ∀ᵐ x ∂P, ∀ k, X.profile k x = logitProfile support β (X.score k x)
  feedback : ∀ᵐ x ∂P, ∀ k, X.score k x = estimate κ v
    (fun j => X.menu j x) (fun j => X.choice j x) (fun j => X.reward j x) k

variable [IsProbabilityMeasure P] {X β κ v}

theorem Reweights.bounded (h : Reweights X β κ v) :
    ∀ᵐ x ∂P, ∀ k, ‖X.score k x‖ ≤ ‖v‖ + 1 := by
  filter_upwards [h.deterministic, h.feedback, X.choiceAvailable] with x hr hs ha k
  rw [hs k]
  exact estimate_bound κ v _ _ _ k ha hr

theorem Reweights.samples (h : Reweights X β κ v) :
    ∀ᵐ x ∂P, ∀ w : Menu support, ∀ s ∈ w.val,
      Tendsto (fun n => ((dates X w s n x).card : ℝ)) atTop atTop :=
  persistent X β (add_nonneg (norm_nonneg v) zero_le_one) h.policy h.bounded

theorem Reweights.scores (h : Reweights X β κ v) :
    ∀ᵐ x ∂P, Tendsto (fun k => X.score k x) atTop (𝓝 (Mixed.scores (5/8))) := by
  filter_upwards [h.samples, h.deterministic, h.feedback, X.choiceAvailable]
    with x hcnt hr hv ha
  let c := fun j => X.choice j x
  let m := fun j => X.menu j x
  let r := fun j => X.reward j x
  have ht (w : Menu support) (s : Label) (hs : s ∈ w.val) :
      Tendsto (fun n => (visitsBefore c n s : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (hcnt w s hs)
    exact Nat.cast_le.mpr (Finset.card_le_card fun i hi => by
      obtain ⟨hit,_,his⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hit,his⟩)
  have he (k : ℕ) : r k = Mixed.row (m k).val (c k) :=
    (hr k).trans (Mixed.payoff_at _ (ha k))
  have hl (k : ℕ) (hk : c k = A) : r k = 3/5 := by rw [he k, hk]; rfl
  have hu (k : ℕ) (hk : c k = B) : r k = 2/3 := by rw [he k, hk]; rfl
  have both : ∀ᶠ n in atTop, ready m c n := by
    filter_upwards [(hcnt menuAC C (by decide)).eventually (eventually_gt_atTop 0),
      (hcnt menuBC C (by decide)).eventually (eventually_gt_atTop 0)] with n h₁ h₂
    exact ⟨Nat.cast_pos.mp h₁,Nat.cast_pos.mp h₂⟩
  apply tendsto_pi_nhds.mpr
  intro s
  cases s with
  | A =>
    refine (harmonic_limit κ v c r A hl (ht menuAC A (by decide))).congr'
      (.of_forall fun k => ?_)
    change learningValuation κ v c r k A = X.score k x A
    rw [hv k, estimate, ite_eq_right (fun hs => Label.noConfusion hs.1)]
  | B =>
    refine (harmonic_limit κ v c r B hu (ht menuBC B (by decide))).congr'
      (.of_forall fun k => ?_)
    change learningValuation κ v c r k B = X.score k x B
    rw [hv k, estimate, ite_eq_right (fun hs => Label.noConfusion hs.1)]
  | C =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [both] with k hk
    rw [hv k, estimate_ready _ _ _ _ _ k hr hk]
    rfl

theorem Reweights.choice (h : Reweights X β κ v) :
    ∀ᵐ x ∂P, Tendsto (fun k => X.profile k x) atTop
      (𝓝 (logitProfile support β (Mixed.scores (5/8)))) := by
  filter_upwards [h.scores, h.policy] with x hs hp
  have hc : Continuous (fun z : Valuation Label => logitProfile support β z) :=
    (continuous_logitProfile_joint support).comp (continuous_id.prodMk (continuous_const (y := β)))
  exact ((hc.tendsto _).comp hs).congr' (.of_forall fun k => (hp k).symm)

theorem Reweights.realized (h : Reweights X β κ v) :
    ∀ᵐ x ∂P, Tendsto (prefixMean (fun j => X.reward j x)) atTop
      (𝓝 (welfare Mixed.tree (logitProfile support β (Mixed.scores (5/8))))) := by
  filter_upwards [h.choice, ae_all_iff.mpr (X.conditionalReward),
    Probability.onlineInnovation_strongLaw X.H X.reward X.rewardNext X.memLp X.second]
    with x hc hr hd
  have hw := ((continuous_welfare Mixed.tree).tendsto _).comp hc
  have ht := hw.cesaro.add hd.2
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply, Pi.sub_apply, hr, Finset.sum_sub_distrib,
    prefixMean, div_eq_inv_mul, mul_sub, add_sub_cancel]

end CQL.ScoreBoundaries
