module

public import CQL.Probability.EscapeExcitationLaw
public import CQL.Probability.OnlineInnovations
public import CQL.Probability.MenuCalendar
public import CQL.Probability.ObservedInformation

/-! # The law of large numbers for every observed menu and choice pair -/

@[expose] public section
noncomputable section
namespace CQL.Probability
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {w : Finset S} {s : S}

def occurrence (D : ObjectiveModel A S) (X : Draws Ω A S) (w : Finset S) (s : S) (k : ℕ) :=
  (observed D X k ⁻¹' incidenceCell w s).indicator (fun _ => (1:ℝ))

theorem ObjectiveSampling.occurrence_law (h : ObjectiveSampling D R X P β κ v₀)
    (hw : 0 < rawMenuMass D w) (hs : s ∈ w) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      (occurrence D X w s k x - rawMenuMass D w * logit β (pathValue X κ v₀ k x) w s)) /
      (n:ℝ)) atTop (𝓝 0) := by
  let := h.classDiscrete
  let := mixture_probability D R hw hs
  let I := occurrence D X w s
  have hn (k : ℕ) : Measurable[h.filtration (k+1)] (I k) :=
    measurable_const.indicator (((historyInfo_eval (observed D X) (Nat.lt_succ_self k)).mono
      (observedInfo_le_beforeMenu D X (k+1)) le_rfl) (measurableSet_incidenceCell _ _))
  have hb (k : ℕ) (x : Ω) : ‖I k x‖ ≤ 1 := by
    unfold I occurrence
    by_cases hx : x ∈ observed D X k ⁻¹' incidenceCell w s <;> simp [hx]
  have hi (k : ℕ) : MemLp (I k) 2 P := MemLp.of_bound
    ((hn k).mono (h.filtration.le _) le_rfl).aestronglyMeasurable 1 (.of_forall (hb k))
  have hM (k : ℕ) : P[(I k)^2 | h.filtration k] ≤ᵐ[P] fun _ => (1:ℝ) := by
    have hu : (I k)^2 ≤ᵐ[P] fun _ => (1:ℝ) := by
      apply ae_of_all
      intro x
      change I k x ^ 2 ≤ 1
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_one₀ (norm_nonneg _) (hb k x)
    have hm := condExp_mono (m := h.filtration k) (hi k).integrable_sq (integrable_const 1) hu
    rwa [condExp_const (h.filtration.le k)] at hm
  have hc : ∀ᵐ x ∂P, ∀ k, P[I k | h.filtration k] x =
      rawMenuMass D w * logit β (pathValue X κ v₀ k x) w s := by
    rw [ae_all_iff]
    intro k
    have ht := h.incidence_condExp k w s (g := fun _ => (1:ℝ))
      measurable_const (integrable_const 1)
    filter_upwards [ht] with x hx
    simp only [integral_const,probReal_univ,one_smul,mul_one] at hx
    exact hx
  filter_upwards [onlineInnovation_strongLaw h.filtration I hn hi hM,hc] with x hx he
  simpa only [Pi.sub_apply,he] using hx.2

end CQL.Probability
