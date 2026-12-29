module

public import CQL.Math.EscapePotential
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.Ring

/-!
# Conditioning a radial estimate under second moments

The potential and its product with the scaled squared radius are bounded.
All products whose conditional expectations are taken below are integrable
on the entire probability space, even before restricting to local histories.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.Escape

variable {Ω : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {f f' g g' : Ω → ℝ}

private structure Evaluates (P : Measure Ω) (F : MeasurableSpace Ω) (f g : Ω → ℝ) : Prop where
  integrable : Integrable f P
  eq : P[f | F] =ᵐ[P] g

private theorem Evaluates.raw (h : Integrable f P) : Evaluates P F f P[f | F] :=
  ⟨h, .rfl⟩

private theorem Evaluates.add (h : Evaluates P F f g) (k : Evaluates P F f' g') :
    Evaluates P F (fun x => f x + f' x) (fun x => g x + g' x) :=
  ⟨h.integrable.add k.integrable, (condExp_add h.integrable k.integrable F).trans (h.eq.add k.eq)⟩

private theorem Evaluates.sub (h : Evaluates P F f g) (k : Evaluates P F f' g') :
    Evaluates P F (fun x => f x - f' x) (fun x => g x - g' x) :=
  ⟨h.integrable.sub k.integrable, (condExp_sub h.integrable k.integrable F).trans (h.eq.sub k.eq)⟩

private theorem Evaluates.scale (a : ℝ) (h : Evaluates P F f g) :
    Evaluates P F (fun x => a * f x) (fun x => a * g x) := by
  refine ⟨h.integrable.const_mul a, (condExp_smul a f F).trans ?_⟩
  filter_upwards [h.eq] with x hx using congrArg (a * ·) hx

private theorem Evaluates.weight (hm : F ≤ mΩ) {w : Ω → ℝ}
    (hw : Measurable[F] w) (hb : ∀ x, ‖w x‖ ≤ 1) (h : Evaluates P F f g) :
    Evaluates P F (fun x => w x * f x) (fun x => w x * g x) := by
  have hwf := h.integrable.bdd_mul ((hw.mono hm le_rfl).aestronglyMeasurable) (.of_forall hb)
  refine ⟨hwf, (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable
    hwf h.integrable).trans ?_⟩
  filter_upwards [h.eq] with x hx using congrArg (w x * ·) hx

variable [IsProbabilityMeasure P]

private theorem Evaluates.const (hm : F ≤ mΩ) (a : ℝ) :
    Evaluates P F (fun _ => a) (fun _ => a) :=
  ⟨integrable_const _, EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable hm stronglyMeasurable_const (integrable_const a))⟩

theorem test_integrable {q : ℝ} (hq : 0 ≤ q) {W : Ω → ℝ × ℝ} (hW : Measurable[mΩ] W) :
    Integrable (fun x => test q (W x)) P :=
  (integrable_const (μ := P) (1 : ℝ)).mono'
    (((continuous_test hq).measurable.comp hW).aestronglyMeasurable)
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (test_pos hq _)]
      exact test_le_one hq _)

theorem sq_test_integrable {q : ℝ} (hq : 0 ≤ q) {W : Ω → ℝ × ℝ} (hW : Measurable[mΩ] W) :
    Integrable (fun x => test q (W x) ^ 2) P :=
  (integrable_const (μ := P) (1 : ℝ)).mono'
    ((((continuous_test hq).pow 2).measurable.comp hW).aestronglyMeasurable)
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_test_le_one hq _)

private theorem change_decomp (q h η : ℝ) (z : ℝ × ℝ) (d b e : ℝ) :
    change q h η z d b e =
      q * h * (test q z ^ 2 * (2 * d + h * (η * b - η ^ 2 / 2 - η ^ 2 * e)) -
        test q z ^ 2 * (q * energy z) * (h * (η ^ 2 + 2 * e))) := by
  unfold change
  ring

private theorem evaluate_change (hm : F ≤ mΩ) {W : Ω → ℝ × ℝ} (hW : Measurable[F] W)
    {q : ℝ} (hq : 0 ≤ q) (h η : ℝ) {d a e : Ω → ℝ}
    (hd : Integrable d P) (ha : Integrable a P) (he : Integrable e P) :
    Evaluates P F (fun x => change q h η (W x) (d x) (a x) (e x))
      (fun x => change q h η (W x) (P[d | F] x) (P[a | F] x) (P[e | F] x)) := by
  have hw : Measurable[F] (fun x => test q (W x) ^ 2) :=
    ((continuous_test hq).pow 2).measurable.comp hW
  have hb (x : Ω) : ‖test q (W x) ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_test_le_one hq _
  have hv : Measurable[F] (fun x => test q (W x) ^ 2 * (q * energy (W x))) :=
    hw.mul (measurable_const.mul (continuous_energy.measurable.comp hW))
  have hc (x : Ω) : ‖test q (W x) ^ 2 * (q * energy (W x))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hq (energy_nonneg _)))]
    exact sq_test_mul_le hq _
  have ED := Evaluates.raw (P := P) (F := F) hd
  have EA := Evaluates.raw (P := P) (F := F) ha
  have EE := Evaluates.raw (P := P) (F := F) he
  have h₁ := ((ED.scale 2).add ((((EA.scale η).sub (.const hm (η ^ 2 / 2))).sub
    (EE.scale (η ^ 2))).scale h)).weight hm hw hb
  have h₂ := (((Evaluates.const (P := P) hm (η ^ 2)).add (EE.scale 2)).scale h).weight hm hv hc
  simp only [change_decomp]
  exact (h₁.sub h₂).scale (q * h)

variable {W R : Ω → ℝ × ℝ}

omit [IsProbabilityMeasure P] in
theorem energy_integrable (hr : MemLp R 2 P) :
    Integrable (fun x => energy (R x)) P :=
  ((hr.continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_sq).add
    ((hr.continuousLinearMap_comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_sq)

omit [IsProbabilityMeasure P] in
theorem pairing_integrable (hw : MemLp W 2 P) (hr : MemLp R 2 P) :
    Integrable (fun x => pairing (W x) (R x)) P := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  exact ((hw.continuousLinearMap_comp L).integrable_mul (hr.continuousLinearMap_comp L)).add
    ((hw.continuousLinearMap_comp M).integrable_mul (hr.continuousLinearMap_comp M))

private theorem scalar_pull (hW : Measurable[F] W) (hw : MemLp W 2 P) (hr : MemLp R 2 P)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    Evaluates P F (fun x => L (W x) * L (R x)) (fun x => L (W x) * L (P[R | F] x)) := by
  have ha := hw.continuousLinearMap_comp L
  have hb := hr.continuousLinearMap_comp L
  have hc := ha.integrable_mul hb
  refine ⟨hc, (condExp_mul_of_stronglyMeasurable_left
    (L.continuous.measurable.comp hW).stronglyMeasurable hc (hb.integrable one_le_two)).trans ?_⟩
  filter_upwards [L.comp_condExp_comm (m := F) (hr.integrable one_le_two)] with x hx
  exact congrArg (L (W x) * ·) hx.symm

theorem pairing_condExp (hW : Measurable[F] W) (hw : MemLp W 2 P) (hr : MemLp R 2 P) :
    P[fun x => pairing (W x) (R x) | F] =ᵐ[P] fun x => pairing (W x) (P[R | F] x) :=
  ((scalar_pull hW hw hr (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (scalar_pull hW hw hr (ContinuousLinearMap.snd ℝ ℝ ℝ))).eq

/-- Only conditional means and a local energy bound enter the comparison.
The predictable value is needed only at time n. -/
structure LocalBound (P : Measure Ω) (F : MeasurableSpace Ω) (W R : Ω → ℝ × ℝ)
    (U : Ω → ℝ) (b K : ℝ) (x : Ω) : Prop where
  radial : energy (W x) / 2 - ‖W x‖ * U x ≤ pairing (W x) (P[R | F] x)
  excite : b ≤ P[fun y => |(R y).1| | F] x
  second : P[fun y => energy (R y) | F] x ≤ K

/-- Fixed-scale comparison on a single pre-menu event. The event used
on the left may shrink after the next realized draw. -/
theorem Scale.decrease {b K : ℝ} (t : Scale b K) (hK : 0 ≤ K) {q h : ℝ}
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hh' : h ≤ 1) (hqh : q * h ≤ t.γ)
    (hm : F ≤ mΩ) {S T : Set Ω} (hS : MeasurableSet[F] S) (hT : T ⊆ S)
    {Y : Ω → ℝ × ℝ} {U : Ω → ℝ} (hW : Measurable[F] W) (hY : Measurable[mΩ] Y)
    (hw : MemLp W 2 P) (hr : MemLp R 2 P) (hu : Integrable U P) (hu' : 0 ≤ᵐ[P] U)
    (hy : ∀ᵐ x ∂P, Y x = W x + h • R x)
    (ha : ∀ᵐ x ∂P, x ∈ S → LocalBound P F W R U b K x) :
    (∫ x in T, test q (Y x) ∂P) +
      t.η * b / 2 * q * h ^ 2 * (∫ x in S, test q (W x) ^ 2 ∂P) ≤
      (∫ x in S, test q (W x) ∂P) + 2 * Real.sqrt h * (∫ x, U x ∂P) := by
  let c := t.η * b / 2 * q * h ^ 2
  let a := 2 * Real.sqrt h
  let V (x : Ω) := test q (W x)
  let Z (x : Ω) := test q (Y x)
  have hiV : Integrable V P := test_integrable hq (hW.mono hm le_rfl)
  have hiZ : Integrable Z P := test_integrable hq hY
  have hiV2 : Integrable (fun x => V x ^ 2) P := sq_test_integrable hq (hW.mono hm le_rfl)
  have hiA : Integrable (fun x => |(R x).1|) P :=
    ((hr.continuousLinearMap_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable one_le_two).abs
  have hv := evaluate_change hm hW hq h t.η (pairing_integrable hw hr) hiA (energy_integrable hr)
  have hab := condExp_mono (m := F) hv.integrable (hiV.sub hiZ)
    (by
      filter_upwards [hy] with x hx
      change _ ≤ test q (W x) - test q (Y x)
      rw [hx]
      exact change_le_sub hq hh hh' (hqh.trans t.γ_le) _ _ _)
  have hle : (fun x => c * V x ^ 2 - a * U x) ≤ᵐ[P.restrict S] P[V - Z | F] := by
    apply (ae_restrict_iff' (hm _ hS)).2
    filter_upwards [hab, hv.eq, pairing_condExp hW hw hr, hu', ha] with x hx hx' hp hu0 hloc
    intro hs
    have H := hloc hs
    rw [hx', hp] at hx
    exact (t.lower hK hq hh hqh (W x) hu0 H.radial H.excite H.second).trans hx
  have int := integral_mono_ae
    (((hiV2.const_mul c).sub (hu.const_mul a)).integrableOn (s := S))
    integrable_condExp.integrableOn hle
  have ht : (∫ x in T, Z x ∂P) ≤ ∫ x in S, Z x ∂P :=
    setIntegral_mono_set hiZ.integrableOn (.of_forall fun x => (test_pos hq _).le)
      (.of_forall fun _ hx => hT hx)
  have he := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := S) hu hu')
    (show 0 ≤ a by unfold a; positivity)
  change (∫ x in S, c * V x ^ 2 - a * U x ∂P) ≤ ∫ x in S, P[V - Z | F] x ∂P at int
  rw [setIntegral_condExp hm (hiV.sub hiZ) hS, integral_sub
    (hiV2.const_mul c).integrableOn (hu.const_mul a).integrableOn,
    integral_const_mul, integral_const_mul] at int
  simp only [Pi.sub_apply] at int
  rw [integral_sub hiV.integrableOn hiZ.integrableOn] at int
  change (∫ x in T, Z x ∂P) + c * (∫ x in S, V x ^ 2 ∂P) ≤
    (∫ x in S, V x ∂P) + a * (∫ x, U x ∂P)
  linarith only [int, ht, he]

end CQL.Escape
