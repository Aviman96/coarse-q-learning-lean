module

public import CQL.InfiniteMenus.History

/-!
# Infinite objective alternatives and effective menus

December 24, §5.2, physical pages 41–42. Combine the two mixtures,
the conditional sampling calculation and the retained harmonic path.
Other results can use the induced tree subject to their own hypotheses.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.InfiniteMenus.Data
open Probability Cycling.Robust.Attainment.Sampling

variable {Z A S : Type*} [MeasurableSpace Z] [MeasurableSpace A] [DecidableEq S]
  [Fintype S] (D : Data Z A S)

omit [Fintype S] in
theorem available (z : Z) (s : S) :
    s ∈ (D.menu z).val ↔ ∃ a ∈ D.considered z, D.label a = s := by
  change s ∈ ((D.menu z).val : Set S) ↔ _
  rw [← D.image]
  rfl

/-- Within every supported incidence the mixture draws its representative
from the actual considered set of the correct class. -/
theorem supported_mix {p : PhysicalMenu S} {s : S} (hp : 0 < D.mass p) (hs : s ∈ p.val) :
    IsProbabilityMeasure (D.mix p s) ∧
    ∀ᵐ z ∂D.posterior p, D.menu z = p ∧
      ∀ᵐ a ∂D.implement s z, a ∈ D.considered z ∧ D.label a = s := by
  refine ⟨D.mix_probability hp s,?_⟩
  unfold posterior
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (D.measurable_cell p)] with z hz
  have he : D.menu z = p := hz
  exact ⟨he,D.supported z s (by rwa [he])⟩

/-- Conditioning the state on the observed menu and the chosen class
does not alter the within-cell weights. No denominator is zero. -/
theorem bayes (β : Sensitivity) (v : Valuation S) {p : PhysicalMenu S} {s : S}
    (hp : 0 < D.mass p) (hs : s ∈ p.val) {B : Set Z} (hB : MeasurableSet B) :
    0 < D.mass p * logit β v p.val s ∧
    (∫ z in B ∩ D.cell p, logit β v (D.menu z).val s ∂D.state) /
      (D.mass p * logit β v p.val s) = (D.posterior p).real B := by
  have hσ := (logit_pos_iff β v p.val s).mpr hs
  refine ⟨mul_pos hp hσ,?_⟩
  have he : EqOn (fun z => logit β v (D.menu z).val s) (fun _ => logit β v p.val s)
      (B ∩ D.cell p) := fun z hz => by simp only [show D.menu z = p from hz.2]
  rw [setIntegral_congr_fun (hB.inter (D.measurable_cell p)) he,setIntegral_const,smul_eq_mul,
    mul_div_mul_right _ _ hσ.ne',measureReal_def,measureReal_def,posterior,smul_apply,smul_eq_mul,
    Measure.restrict_apply hB,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

/-- On the original labels the finite experiment uses the signed mean of
the integrated physical law at each supported incidence. -/
theorem finite_payoff {M₂ : ℝ} (h : D.Moments M₂) {p : PhysicalMenu S} {s : S}
    (hp : 0 < D.mass p) (hs : s ∈ p.val) :
    D.finite.payoff p.val s = D.payoff p s := by
  rw [← D.finite.mixture_mean (M₂ := M₂)
    (fun q i _ => (h.finite q i).1) (fun q i _ => (h.finite q i).2),D.finite_mix hp hs,h.mean hp hs]

/-- At every sample, the retained valuation uses the actual class and
reward streams. Neither hidden state nor representative affects the count. -/
theorem path {Ω : Type*} (m : ℕ → Ω → Z) (c : ℕ → Ω → S) (r : ℕ → Ω → ℝ)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) (n : ℕ) :
    D.finite.grid κ v₀ (fun k => D.observations m c r k x) n =
      (D.finite.model.restrictValuation
        (learningValuation κ v₀ (fun j => c j x) (fun j => r j x) n),
        fun s => (κ.val s.val + visitsBefore (fun j => c j x) n s.val) /
          ((∑ i : D.finite.model.ActiveClass, κ.val i.val) + n)) := rfl

theorem clock (κ : Prior S) (n : ℕ) :
    (retainedMesh D.finite.model κ).time n =
      ∑ j ∈ Finset.range n, 1 / ((∑ i : D.finite.model.ActiveClass, κ.val i.val) + j + 1) :=
  D.finite.clock κ n

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem incidence (β : Sensitivity) (v : Valuation S) {p : PhysicalMenu S} {s : S}
    (hp : 0 < D.mass p) (hs : s ∈ p.val) {B : Set ℝ} (hB : MeasurableSet B) :
    D.experiment β v ({p.val} ×ˢ ({s} ×ˢ B)) =
      ENNReal.ofReal (D.mass p * logit β v p.val s) * D.mix p s B := by
  rw [D.reduction,reducedStep_menu_choice_reward _ _ _ _ _ _ hB,
    D.finite.original_mass,D.finite_mass,D.finite_mix hp hs]

/-- A finite realization exists with fully independent potential rewards.
The finite arms encode menu-class pairs, while the observation space and
the prior remain unchanged. -/
theorem realize (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) :
    ∃ X : Draws (Space (MenuRewards.Arm S)) (MenuRewards.Arm S) S,
      let Q := Cycling.Robust.Attainment.Sampling.law (MenuRewards.Arm S)
      ObjectiveSampling D.finite.model D.finite.rewards X Q β κ v₀ ∧
      D.Conditional (observed D.finite.model X) Q β κ v₀ ∧
      ReducedSampling D.finite.model D.finite.rewards Q β κ v₀ (observed D.finite.model X) := by
  obtain ⟨X,hX,_⟩ := D.finite.realize β κ v₀
  exact ⟨X,hX,conditional_iff.mpr hX.reducedSampling,hX.reducedSampling⟩

variable {D} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → Observation S} {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}
  {M₂ : ℝ}

theorem Conditional.feedback (h : D.Conditional Y P β κ v₀) (hM : D.Moments M₂) (k : ℕ) :
    let H := historyInfo Y k ⊔ information (fun x => ((Y k x).1,(Y k x).2.1))
    (P[fun x => (Y k x).2.2 | H] =ᵐ[P] fun x => D.finite.payoff (Y k x).1 (Y k x).2.1) ∧
    ∀ᵐ x ∂P, P[fun y => (Y k y).2.2 ^ 2 | H] x ≤ M₂ :=
  D.finite.conditional_feedback (fun p s _ => (hM.finite p s).1)
    (fun p s _ => (hM.finite p s).2) h.finite k

/-- In particular, the harmonic approximation and joint cluster set
conclusions of Proposition 1 apply on the original observation space. -/
theorem Conditional.approximation (h : D.Conditional Y P β κ v₀) (hM : D.Moments M₂) :
    ∀ᵐ x ∂P, D.finite.Approximates β κ v₀ (fun k => Y k x) :=
  D.finite.conditional_approximation (M₂ := M₂) (fun p s _ => (hM.finite p s).1)
    (fun p s _ => (hM.finite p s).2) h.finite

end CQL.InfiniteMenus.Data
