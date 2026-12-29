module

public import CQL.NormalLearning.Moments
public import CQL.Probability.PersistentSampling

/-!
# Subjective updating along adaptive choices

December §5.1, lines 1742–1769, and the observation protocol at lines
167–205. Menu and choice probabilities may depend on the realized prefix
but are fixed when the unknown parameter varies in Bayes' formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
namespace CQL.NormalLearning
open Probability

variable {S : Type*} [Fintype S] [DecidableEq S]
  (v : Noise S) (κ : Prior S) (v₀ : Valuation S) (c : ℕ → S) (r : ℕ → ℝ)

omit [DecidableEq S] in
/-- The density formula does not depend on how the finite prefix is extended. -/
theorem posterior_prefix {k : ℕ} {c' : ℕ → S} {r' : ℕ → ℝ}
    (hc : ∀ j < k, c j = c' j) (hr : ∀ j < k, r j = r' j) :
    posterior v κ v₀ c r k = posterior v κ v₀ c' r' k := by
  have he : raw v κ v₀ c r k = raw v κ v₀ c' r' k := by
    funext u
    unfold raw
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hc _ (Finset.mem_range.mp hj), hr _ (Finset.mem_range.mp hj)]
  unfold posterior
  rw [he]

/-- At time zero this is independence of the priors. At later dates
it is a consequence of the likelihood factorization. -/
theorem posterior_independent (k : ℕ) :
    iIndepFun (fun s : S => (Function.eval s : (S → ℝ) → ℝ)) (posterior v κ v₀ c r k) := by
  rw [posterior_product]
  unfold marginal
  exact iIndepFun_pi (X := fun _ : S => @id ℝ) (fun _ => measurable_id.aemeasurable)

/-- Even when other classes have been sampled repeatedly, an unsampled
class retains its full prior law. -/
theorem unvisited {k : ℕ} {s : S} (hc : ∀ j < k, c j ≠ s) :
    belief v κ v₀ c r k s =
      gaussianReal (v₀ s) (v.val s / ⟨κ.val s, (κ.property s).le⟩) := by
  have hn : visitsBefore c k s = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr fun j hj => hc j (Finset.mem_range.mp hj)
  have he : weight κ c k s = ⟨κ.val s, (κ.property s).le⟩ := by
    apply NNReal.eq
    simp [weight, hn]
  have hs : (∑ j ∈ Finset.range k, visitIndicator c j s * r j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      simp [visitIndicator, hc j (Finset.mem_range.mp hj)]
  rw [belief_eq, varianceAt, he, learningValuation_eq_sampleAverage, hs, hn, Nat.cast_zero,
    add_zero, add_zero, mul_div_cancel_left₀ _ (κ.property s).ne']

variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)
  (β : Sensitivity) (w : ℕ → Finset S)

/-- Prior times the joint likelihood of observed menus, adaptive choices
and real rewards. Only the chosen class contributes an observation. -/
def observedDensity (k : ℕ) (u : S → ℝ) :=
  (∏ s, priorDensity v κ v₀ s (u s)) *
    ∏ j ∈ Finset.range k, (rawMenuMass D (w j) *
      logit β (learningValuation κ v₀ c r j) (w j) (c j)) *
        gaussianPDFReal (u (c j)) (v.val (c j)) (r j)

/-- Any history with supported menus and feasible choices is admitted,
including individual reward observations with subjective probability zero. -/
theorem adaptive_bayes (k : ℕ)
    (hs : ∀ j < k, 0 < rawMenuMass D (w j) ∧ c j ∈ w j) :
    let L := observedDensity v κ v₀ c r D β w k
    Integrable L ∧ (∀ u, 0 < L u) ∧ 0 < (∫ u, L u) ∧
      volume.withDensity (fun u => ENNReal.ofReal (L u / (∫ z, L z))) =
        posterior v κ v₀ c r k := by
  let d := ∏ j ∈ Finset.range k, rawMenuMass D (w j) *
    logit β (learningValuation κ v₀ c r j) (w j) (c j)
  have hd : 0 < d := by
    refine Finset.prod_pos fun j hj => ?_
    obtain ⟨hp, hm⟩ := hs j (Finset.mem_range.mp hj)
    exact mul_pos hp ((logit_pos_iff _ _ _ _).mpr hm)
  have he : observedDensity v κ v₀ c r D β w k = fun u => d * raw v κ v₀ c r k u := by
    funext u
    rw [observedDensity, Finset.prod_mul_distrib, raw, mul_left_comm]
  dsimp only
  rw [he, posterior_product]
  obtain ⟨hi,hp,hz,_⟩ := pointwise v κ v₀ c r k hd
  exact ⟨hi,hp,hz,(bayes v κ v₀ c r k hd).2⟩

variable {D β κ v₀} {Ω : Type*} [MeasurableSpace A] [MeasurableSpace S]
  [MeasurableSpace Ω] {R : RewardLaws A} {P : Measure Ω} {X : Draws Ω A S}

/-- In the physical experiment all observed prefixes satisfy the support
condition together. This claim needs no hypothesis on reward moments. -/
theorem observed_support (h : ObjectiveSampling D R X P β κ v₀) :
    ∀ᵐ x ∂P, ∀ j, 0 < rawMenuMass D (observed D X j x).1 ∧
      X.choice j x ∈ (observed D X j x).1 := by
  filter_upwards [ae_all_iff.mpr h.menuMass_pos_ae, h.supportedArm] with x hm ha j
  refine ⟨(hm j).trans_le ?_, (representatives_nonempty_iff _ _ _).mp ⟨_,ha j⟩⟩
  apply Finset.single_le_sum (fun p _ => D.mass_nonneg p)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

omit [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω] in
theorem observed_estimate (D : ObjectiveModel A S) (X : Draws Ω A S)
    (κ : Prior S) (v₀ : Valuation S) (x : Ω) (k : ℕ) :
    estimate v κ v₀ (fun j => X.choice j x) (fun j => reward X j x) k =
      valueAtHistory κ v₀ (past (observed D X) k x) := by
  rw [estimate_eq, valueAtHistory_past]
  rfl

end CQL.NormalLearning
