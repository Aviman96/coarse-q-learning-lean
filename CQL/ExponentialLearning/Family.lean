module

public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular scalar natural exponential families

December 24, §5.1, footnote 41, physical page 40. The natural domain is determined
by the carrier and statistic. The carrier need not be finite or normalized.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace CQL.ExponentialLearning

/-- A regular family on its entire domain of finite exponential moments. -/
structure Family (Ω : Type*) [MeasurableSpace Ω] where
  carrier : Measure Ω
  stat : Ω → ℝ
  measurable : Measurable stat
  nonzero : carrier ≠ 0
  regular : IsOpen (integrableExpSet stat carrier)
  inhabited : (integrableExpSet stat carrier).Nonempty

namespace Family

variable {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω)

/-- All and only finite values of the partition integral. -/
def domain : Set ℝ := integrableExpSet F.stat F.carrier

/-- Log partition function, used only on the natural domain. -/
def A : ℝ → ℝ := cgf F.stat F.carrier

/-- Sampling distribution at a natural parameter. -/
def law (θ : ℝ) : Measure Ω := F.carrier.tilted (θ * F.stat ·)

/-- Likelihood relative to the carrier, including at non-atoms. -/
def likelihood (r : Ω) (θ : ℝ) : ℝ := exp (θ * F.stat r - F.A θ)

/-- Mean parameter. Its identification with the sampling expectation is proved below. -/
def mean : ℝ → ℝ := deriv F.A

theorem mem_interior {θ : ℝ} (hθ : θ ∈ F.domain) :
    θ ∈ interior (integrableExpSet F.stat F.carrier) := by
  rwa [F.regular.interior_eq]

theorem convex_domain : Convex ℝ F.domain := convex_integrableExpSet

theorem law_density {θ : ℝ} (hθ : θ ∈ F.domain) :
    F.law θ = F.carrier.withDensity (fun r ↦ ENNReal.ofReal (F.likelihood r θ)) := by
  ext1 s hs
  rw [law, tilted_mul_apply_cgf' hs hθ, withDensity_apply _ hs]
  rfl

theorem sampling {θ : ℝ} (hθ : θ ∈ F.domain) :
    IsProbabilityMeasure (F.law θ) ∧ Integrable F.stat (F.law θ) ∧
      (∫ r, F.stat r ∂F.law θ) = F.mean θ := by
  let : NeZero F.carrier := ⟨F.nonzero⟩
  have ht := F.mem_interior hθ
  exact ⟨isProbabilityMeasure_tilted (f := (θ * F.stat ·)) hθ,
    memLp_one_iff_integrable.mp (by simpa [law] using memLp_tilted_mul ht 1),
    integral_tilted_mul_self ht⟩

theorem hasDerivAt_A {θ : ℝ} (hθ : θ ∈ F.domain) : HasDerivAt F.A (F.mean θ) θ :=
  (analyticAt_cgf (F.mem_interior hθ)).differentiableAt.hasDerivAt

theorem analyticAt_mean {θ : ℝ} (hθ : θ ∈ F.domain) : AnalyticAt ℝ F.mean θ :=
  (analyticAt_cgf (F.mem_interior hθ)).deriv

theorem monotone_mean : MonotoneOn F.mean F.domain := by
  apply monotoneOn_of_deriv_nonneg F.convex_domain
  · exact fun _ hx ↦ (F.analyticAt_mean hx).continuousAt.continuousWithinAt
  · exact fun _ hx ↦ (F.analyticAt_mean (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hv := variance_tilted_mul (F.mem_interior (interior_subset hx))
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hv
    exact hv ▸ variance_nonneg _ _

/-- Potential whose negative multiple is the log prior density. -/
def potential (z θ : ℝ) : ℝ := F.A θ - θ * z

theorem convex_potential (z : ℝ) : ConvexOn ℝ F.domain (F.potential z) := by
  have h : ConvexOn ℝ F.domain F.A :=
    MonotoneOn.convexOn_of_deriv F.convex_domain
      (fun _ hx ↦ (F.hasDerivAt_A hx).continuousAt.continuousWithinAt)
      (fun _ hx ↦ (F.hasDerivAt_A (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (F.monotone_mean.mono interior_subset)
  have hl : ConcaveOn ℝ F.domain (fun θ ↦ θ * z) := by
    refine ⟨F.convex_domain, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  exact h.sub hl

/-- Unnormalized Diaconis–Ylvisaker log density with respect to Lebesgue measure on D. -/
def logWeight (w z θ : ℝ) : ℝ := -w * F.potential z θ

def weight (w z θ : ℝ) : ℝ := exp (F.logWeight w z θ)

/-- The reference measure on the natural parameter. -/
def base : Measure ℝ := volume.restrict F.domain

theorem base_ne_zero : F.base ≠ 0 :=
  mt Measure.restrict_eq_zero.mp (F.regular.measure_ne_zero volume F.inhabited)

/-- Propriety requires a finite normalizer. Strict positivity follows from the open,
nonempty domain and strict positivity of the integrand. -/
def Proper (w z : ℝ) : Prop := Integrable (F.weight w z) F.base

/-- The normalized conjugate measure in natural coordinates. -/
def dy (w z : ℝ) : Measure ℝ := F.base.tilted (F.logWeight w z)

theorem dy_probability {w z : ℝ} (hp : F.Proper w z) : IsProbabilityMeasure (F.dy w z) := by
  let : NeZero F.base := ⟨F.base_ne_zero⟩
  exact isProbabilityMeasure_tilted (f := F.logWeight w z) hp

theorem weight_pos (w z θ : ℝ) : 0 < F.weight w z θ := exp_pos _

theorem hasDerivAt_potential (z : ℝ) {x : ℝ} (hx : x ∈ F.domain) :
    HasDerivAt (F.potential z) (F.mean x - z) x := by
  have hd := (hasDerivAt_id' x).mul_const z
  rw [one_mul] at hd
  exact (F.hasDerivAt_A hx).sub hd

theorem hasDerivAt_weight (w z : ℝ) {θ : ℝ} (hθ : θ ∈ F.domain) :
    HasDerivAt (F.weight w z) (w * (z - F.mean θ) * F.weight w z θ) θ := by
  have hp := F.hasDerivAt_potential z hθ
  have hl : HasDerivAt (F.logWeight w z) (w * (z - F.mean θ)) θ := by
    rw [show w * (z - F.mean θ) = -w * (F.mean θ - z) by ring]
    exact hp.const_mul _
  rw [mul_comm _ (F.weight w z θ)]
  exact hl.exp

end Family
end CQL.ExponentialLearning
