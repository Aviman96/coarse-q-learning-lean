module

public import CQL.TransverseEscape.Covariance
public import CQL.TransverseEscape.VariationCell
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-!
# The covariance at the physical pre-menu history

December 24, Appendix A, lines 2553–2570 and 2602–2604. On each supported
incidence the two linear coordinates of the observation are affine in
the observed reward. Integrate their product using the conditional
incidence law, then subtract the product of the pre-menu predictions.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Avoidance ExpandingVariation GenericSelection Probability MeasureTheory Filter Set

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    {D : ObjectiveModel A S} {R : RewardLaws A} {M₂ : ℝ} {β : Sensitivity}

/-- Rewrite the centered frozen moment in terms of raw second moments. -/
theorem covarianceEntry_weights (hm : RewardMoments D R M₂)
    (β : Sensitivity) (v : Valuation D.ActiveClass)
    (L M : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
    let T := D.reducedTree
    let p := prediction T β v
    covarianceEntry D R L M (weights T β v) =
      (∑ j, weights T β v j *
        ∫ r, L (outcome j.2.val r) * M (outcome j.2.val r) ∂law D R j) - L p * M p := by
  intro T p
  have he (f : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
      ∑ j, weights T β v j * f (mean T j) = f p := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f (weighted T β v)
  unfold covarianceEntry
  rw [weighted]
  simp only [mixed_entry hm]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hM : ∑ j, weights T β v j * (L p * M (mean T j)) = L p * M p := by
    conv_rhs => rhs; rw [← he M]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hM]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [he L, unit_mass]
  ring

namespace Variation

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Draws Ω A S}
    {κ : Prior S} {v₀ : Valuation S}

omit [IsProbabilityMeasure P] in
theorem unique_cell (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) :
    ∀ᵐ x ∂P, ∃! j, x ∈ cell D X k j := by
  filter_upwards [h.menuMass_pos_ae k, h.activeChoices, h.supportedArm] with x hm hc ha
  let w : Menu D.reducedTree.support := ⟨D.classMenu (X.menu k x),
    (D.mem_reducedSupport _).2 ((D.fiberMass_pos_iff _).2 ⟨_, rfl, hm⟩)⟩
  let i : D.ActiveClass := ⟨X.choice k x, hc k⟩
  have hi : i ∈ w.val := (D.mem_classMenu _ _).2
    ((representatives_nonempty_iff _ _ _).mp ⟨_, ha k⟩)
  refine ⟨⟨w, i, hi⟩, ⟨(D.originalMenu_classMenu hm).symm, rfl, mem_univ _⟩, ?_⟩
  rintro ⟨w', i', hi'⟩ h'
  have he : w' = w := Subtype.ext (Finset.map_injective (Function.Embedding.subtype _)
    ((show (X.menu k x).val.image D.classOf = D.originalMenu w'.val from h'.1).symm.trans
      (D.originalMenu_classMenu hm).symm))
  have he' : i' = i := Subtype.ext (show X.choice k x = i'.val from h'.2.1).symm
  subst w' i'
  rfl

/-- Integrating one test per incidence is valid on the original histories. -/
theorem conditional_cells (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ)
    (g : Incidence D.reducedTree.support → ℝ → ℝ)
    (hg : ∀ j, Measurable (g j)) (hi : ∀ j, Integrable (g j ∘ reward X k) P)
    {f : Ω → ℝ} (hf : ∀ j, ∀ x ∈ cell D X k j, f x = g j (reward X k x)) :
    P[f | beforeMenu X k] =ᵐ[P] fun x =>
      ∑ j, weights D.reducedTree β (retainedValue D X κ v₀ k x) j *
        ∫ r, g j r ∂law D R j := by
  let F (j : Incidence D.reducedTree.support) :=
    (cell D X k j).indicator (g j ∘ reward X k)
  have he : f =ᵐ[P] ∑ j, F j := by
    filter_upwards [unique_cell h k] with x hx
    obtain ⟨j, hj, hj'⟩ := hx
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [show F j x = _ from indicator_of_mem hj _]
      exact hf j x hj
    · intro i _ hne
      exact indicator_of_notMem (fun hi' => hne (hj' i hi')) _
  have hc (j) : P[F j | beforeMenu X k] =ᵐ[P] fun x =>
      weights D.reducedTree β (retainedValue D X κ v₀ k x) j *
        ∫ r, g j r ∂law D R j := by
    refine (h.incidence_condExp k _ _ (hg j) (hi j)).trans (.of_forall fun x => ?_)
    change rawMenuMass D (D.originalMenu j.1.val) * logit β _ _ j.2.val.val *
      (∫ r, g j r ∂law D R j) = _
    rw [mass, original_logit _ _ j.2.property]
    rfl
  refine (condExp_congr_ae he).trans ((condExp_finsetSum (f := F)
    (fun j _ => (hi j).indicator (measurable_cell h k j)) _).trans ?_)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hx j

omit [MeasurableSpace A] [MeasurableSpace S] in
theorem centered_product {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {u v a b : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (ha' : StronglyMeasurable[m] a) (hb' : StronglyMeasurable[m] b)
    (hu' : P[u | m] =ᵐ[P] 0) (hv' : P[v | m] =ᵐ[P] 0) :
    P[(u + a) * (v + b) | m] =ᵐ[P] P[u * v | m] + a * b := by
  have huv := hu.integrable_mul hv
  have hav := ha.integrable_mul hv
  have hbu := hb.integrable_mul hu
  have hab := ha.integrable_mul hb
  have he : (u + a) * (v + b) = u * v + a * v + b * u + a * b := by ring
  rw [he]
  filter_upwards [condExp_add ((huv.add hav).add hbu) hab m, condExp_add (huv.add hav) hbu m,
      condExp_add huv hav m, condExp_mul_of_stronglyMeasurable_left ha' hav
        (hv.integrable one_le_two), condExp_mul_of_stronglyMeasurable_left hb' hbu
        (hu.integrable one_le_two), hu', hv'] with x h₁ h₂ h₃ h₄ h₅ hx hy
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.add_apply, h₄, h₅,
    condExp_of_stronglyMeasurable hm (ha'.mul hb') hab, Pi.mul_apply, Pi.mul_apply, hx, hy,
    Pi.zero_apply, mul_zero, mul_zero, add_zero, add_zero, Pi.add_apply]

end Variation

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Draws Ω A S}
    {κ : Prior S} {v₀ : Valuation S}

/-- Every entry of the conditional covariance is the continuous function
of the weights evaluated at the current retained valuation. -/
theorem physical_covariance (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (k : ℕ) (L M : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
    let U := noise D X β κ v₀ k
    P[fun x => L (U x) * M (U x) | beforeMenu X k] =ᵐ[P] fun x =>
      covarianceEntry D R L M (weights D.reducedTree β (retainedValue D X κ v₀ k x)) := by
  intro U
  let V := retainedValue D X κ v₀ k
  let p := fun x => prediction D.reducedTree β (V x)
  let g (j : Incidence D.reducedTree.support) (r : ℝ) :=
    L (outcome j.2.val r) * M (outcome j.2.val r)
  have hr : MemLp (reward X k) 2 P :=
    (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
      (h.selectedRewardMoments hm k).1
  have ha (j : Incidence D.reducedTree.support) (f : Pair D.ActiveClass →ₗ[ℝ] ℝ) :
      Measurable (fun r => f (outcome j.2.val r)) ∧
      MemLp (fun x => f (outcome j.2.val (reward X k x))) 2 P := by
    let a := f (outcome j.2.val 0)
    let b := f (0, Pi.single j.2.val 1)
    have he (r : ℝ) : f (outcome j.2.val r) = a + b * r := by
      simpa only [sub_zero] using affine f j.2.val 0 r
    simp_rw [he]
    exact ⟨measurable_const.add (measurable_const.mul measurable_id),
      (memLp_const a).add (hr.const_mul b)⟩
  let W := ((L ∘ U) + (L ∘ p)) * ((M ∘ U) + (M ∘ p))
  have hw (j) (x : Ω) (hx : x ∈ Variation.cell D X k j) :
      W x = g j (reward X k x) := by
    have hx' : X.choice k x = j.2.val.val := hx.2.1
    have he : U x = outcome j.2.val (reward X k x) - p x := choice_eq _ _ hx'
    simp only [W, Pi.mul_apply, Pi.add_apply, Function.comp_apply, he, map_sub,
      sub_add_cancel, g]
  have hw' := Variation.conditional_cells h k g
    (fun j => (ha j L).1.mul (ha j M).1)
    (fun j => (ha j L).2.integrable_mul (ha j M).2) hw
  have hp : StronglyMeasurable[beforeMenu X k] p :=
    ((continuous_prediction D.reducedTree β).measurable.comp
      (h.jointState_measurable k).fst).stronglyMeasurable
  have hp' : MemLp p 2 P := MemLp.of_bound
    (hp.mono (h.beforeMenu_le k)).aestronglyMeasurable _
    (.of_forall fun x => bounded D.reducedTree β (V x))
  have hu : MemLp U 2 P := noise_moment h hm k
  have hc (f : Pair D.ActiveClass →ₗ[ℝ] ℝ) : P[f ∘ U | beforeMenu X k] =ᵐ[P] 0 := by
    refine (f.toContinuousLinearMap.comp_condExp_comm (hu.integrable one_le_two)).symm.trans ?_
    filter_upwards [noise_centered h hm k] with x hx
    change f (P[U | beforeMenu X k] x) = 0
    exact (congrArg f hx).trans (map_zero f)
  have he := Variation.centered_product (h.beforeMenu_le k)
    (L.toContinuousLinearMap.comp_memLp' hu) (M.toContinuousLinearMap.comp_memLp' hu)
    (L.toContinuousLinearMap.comp_memLp' hp') (M.toContinuousLinearMap.comp_memLp' hp')
    (L.continuous_of_finiteDimensional.comp_stronglyMeasurable hp)
    (M.continuous_of_finiteDimensional.comp_stronglyMeasurable hp) (hc L) (hc M)
  filter_upwards [he.symm.trans hw'] with x hx
  rw [covarianceEntry_weights hm]
  exact eq_sub_of_add_eq hx

end CQL.TransverseEscape
