module

public import CQL.TransverseEscape.ExitProbability
public import CQL.TransverseEscape.Stationary
public import CQL.TransverseEscape.Residence
public import CQL.TransverseEscape.Remainder

/-!
# The exit estimate for the actual learning process

December 24, Appendix A, lines 2553–2662.
Choose the graph and variation radius at the specified unstable SVE.
Their minimum works with the observed sufficient state and the original
history before each menu. The gain uses the sum of all retained prior
counts. The threshold date is deterministic for the fixed specification.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open MeasureTheory Filter Set Probability Avoidance ExpandingVariation GenericSelection
open scoped Topology

variable {I S Ω U : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [MeasurableSpace I] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel I S} {R : RewardLaws I} {X : Draws Ω I S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] {v : Valuation D.ActiveClass} {d K r : ℝ}
    {Y : Pair D.ActiveClass → U} {A : Pair D.ActiveClass → U →L[ℝ] U}

/-- Joint instantiation of the analytic chart, variation estimate,
truncation, stopped error series and discounted martingale. -/
theorem chart_exit (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v) (he : expanding D.reducedTree β v)
    (e : plus (derivative D.reducedTree β v) ≃L[ℝ] U)
    (hc : Chart (sufficientDrift D.reducedTree β) (stationary D.reducedTree β v) Y A d K r)
    (hp : ∀ u, fderiv ℝ Y (stationary D.reducedTree β v) u =
      e (project (derivative D.reducedTree β v) u)) : PositiveExit h v := by
  let p := stationary D.reducedTree β v
  let W := physicalState D X κ v₀
  let N := noise D X β κ v₀
  let Z := fun k => centeredTruncation P (beforeMenu X k) (N k) (truncationLevel k)
  let V := fun k x => fderiv ℝ Y (W k x) (Z k x)
  let χ := priorMass (retainedPrior D κ)
  let := D.reducedSupport.nonempty_class
  have hχ : 0 < χ := priorMass_pos _
  have hw : ∀ k, StronglyMeasurable[h.filtration k] (W k) :=
    fun k => (state_known h k).stronglyMeasurable
  have hrec : ∀ᵐ x ∂P, ∀ k, W (k+1) x = W k x + gain χ k •
      (sufficientDrift D.reducedTree β (W k x) + N k x) := by
    filter_upwards [(physical h hm).2] with x hx k using (hx k).2
  have hd := hc.smooth.continuous_derivative hc.bound.le
  obtain ⟨s, c, C, g, k₀, hs, hl, hC, hg, hanti, hlim, ht⟩ :=
    physical_truncation h hm hv he e (fderiv ℝ Y) hd hc.smooth.first hp
  -- Preserve the two local estimates on a single open ball. The coordinate
  -- remains defined globally, even for an unbounded jump out of that ball.
  have hr := lt_min hc.radius hs
  have hj := hc.shrink_radius hr (min_le_left _ _)
  let H := inBall W p (min r s)
  have he' := hj.error_total hχ hw hrec (fun k => (ht k).1) (fun _ _ => rfl)
    hC hg hanti hlim (exitBudget c C K) (exitBudget_pos hl C K)
  refine ⟨min r s, hr, exitMass c C K, exitMass_pos hl C K, ?_⟩
  have ht₀ : ∀ᶠ n : ℕ in atTop, χ ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop χ)
  -- All four restrictions on the starting date are deterministic.
  filter_upwards [he', ht₀, eventually_ge_atTop 1, eventually_ge_atTop k₀] with n he₀ hn hn₁ hk
  have hv₀ (i : ℕ) (hi : n ≤ i) :
      ∀ᵐ x ∂P, x ∈ H i → c ≤ P[fun y => ‖V i y‖^2 | h.filtration i] x := by
    filter_upwards [(ht i).2.2 (hk.trans hi)] with x hx h'
    exact hx (lt_of_lt_of_le h' (min_le_right _ _))
  have hi := (hj.rates hχ hw n).exit_probability hn₁ hn hl hC
    (fun i => (ht i).1.projectedTruncation) (fun i => (ht i).1.projectedNorm)
    hv₀ (fun i x hx => (hj.local_data (W i x) hx).2.1)
    (hj.smooth.diff.continuous.comp_stronglyMeasurable (hw n)) he₀
  filter_upwards [hi] with x hx _ using hx

/-- At each unstable SVE the original process has a positive uniform
conditional probability of eventually leaving a fixed neighborhood. -/
theorem positive_exit (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hv : IsSVE D.reducedTree β v) (he : expanding D.reducedTree β v) :
    PositiveExit h v := by
  obtain ⟨_, e, q, d, M, L, K, r, φ, A, _, _, _, _, hp, hc⟩ := stationary_chart hv he
  exact chart_exit h hm hv he e hc hp

end CQL.TransverseEscape
