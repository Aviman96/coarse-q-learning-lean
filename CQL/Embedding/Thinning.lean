module

public import CQL.Embedding.MenuLimits
public import CQL.Embedding.CodedSampling
public import CQL.Embedding.Stopping

/-!
# Sampling at successive original menus

This argument conditions on the entire finite history up to each possible
retained date. It keeps the original probability space and verifies the
objective sampling assumptions for the thinned process.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace CQL.Embedding
open Cycling Probability

theorem labels_discrete (k : ℕ) : MeasurableSingletonClass (Labels k) :=
  ⟨fun _ => measurableSet_sum_iff.mpr ⟨MeasurableSet.of_discrete,MeasurableSet.of_discrete⟩⟩

open Cycling.Robust.Attainment.Sampling in
theorem admits_draws {k : ℕ} (p : Table k) (β : Sensitivity)
    (κ : Prior (Labels k)) (v₀ : Valuation (Labels k)) :
    letI : MeasurableSpace (Cell k) := ⊤
    ∃ X : PhysicalDraws (Space (Cell k)) k, ObjectiveSampling (A := Cell k)
      (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
        X (law (Cell k)) β κ v₀ := by
  let := labels_discrete k
  exact Objective.sampling (enlarged p) (uniformKernel (Objective.label (enlarged p))) β κ v₀

theorem core_discrete (T : ReducedTree Classes) : MeasurableSingletonClass (Objective.Arms T) := by
  constructor
  intro i
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro a
  change MeasurableSet (Sigma.mk a ⁻¹' ({i} : Set (Objective.Arms T)))
  exact MeasurableSet.of_discrete

private theorem menu_integral {I Ω : Type*} [MeasurableSpace I] {F : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → I} {K : Measure I}
    {B : Set Ω} {D : Set I} {g : Ω → ℝ≥0∞}
    (h : HasStepLaw P F Y (fun _ => K)) (hF : F ≤ mΩ)
    (hD : MeasurableSet D) (hg : Measurable[F] g) (hB : MeasurableSet[F] B)
    {c : ℝ≥0∞} (hc : K D = c) :
    ∫⁻ x in B ∩ Y ⁻¹' D, g x ∂P = ∫⁻ x in B, c * g x ∂P := by
  rw [← hc]
  exact h.setLIntegral_event hF hD hg hB

variable {k : ℕ} {p : Table k} {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace (Cell k)]
  {X : PhysicalDraws Ω k} {P : Measure Ω} [IsProbabilityMeasure P]
  {β : Sensitivity} {κ : Prior (Labels k)} {v₀ : Valuation (Labels k)}
  (hs : ObjectiveSampling (A := Cell k) (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
    X P β κ v₀)
include hs

private theorem retained_event {t n : ℕ} (i : OriginalCell) {B : Set Ω}
    (hB : MeasurableSet[beforeMenu X t] B) (hn : ∀ x ∈ B, coreCount X t x = n) :
    P (B ∩ {x | mark (X.arm t x) = some i}) =
      ∫⁻ x in B ∩ {x | (mark (X.arm t x)).isSome},
        ENNReal.ofReal ((core p).1.val i.1 * logit β
          (pathValue (coreDraws p X) (corePrior κ) (left v₀) n x) i.1.val i.2.val) ∂P := by
  let : MeasurableSpace (Objective.Arms (enlarged p)) := ‹MeasurableSpace (Cell k)›
  let := hs.classDiscrete
  let g (x : Ω) := ENNReal.ofReal ((core p).1.val i.1 *
    logit β (left (pathValue X κ v₀ t x)) i.1.val i.2.val)
  have hg : Measurable[beforeMenu X t] g := by
    let : MeasurableSpace Ω := beforeMenu X t
    have hm : Measurable[beforeMenu X t] (fun x => left (pathValue X κ v₀ t x)) :=
      measurable_pi_iff.mpr fun s =>
        (measurable_pi_iff.mp (Objective.path_measurable (enlarged p) X κ v₀ t) (.inl s))
    exact (measurable_const.mul ((measurable_logit β _ _).comp hm)).ennreal_ofReal
  have he : B ∩ {x | (mark (X.arm t x)).isSome} =ᵐ[P] B ∩ X.menu t ⁻¹' coreMenus p := by
    filter_upwards [sample_explained hs] with x hx
    exact and_congr_right fun _ => date_is_core hx t
  have hm : MeasurableSet (coreMenus p) := MeasurableSet.of_discrete
  rw [show {x | mark (X.arm t x) = some i} = X.arm t ⁻¹' {leftCell k i} from
    Set.ext fun _ => mark_iff, Measure.restrict_congr_set he]
  refine Eq.trans (Objective.incidence_event (enlarged p) hs t (leftCell k i) hB) ?_
  calc
    _ = ∫⁻ x in B ∩ X.menu t ⁻¹' coreMenus p, g x ∂P := by
      rw [menu_integral (hs.drawMenu t) (hs.beforeMenu_le t) hm hg hB (core_probability p)]
      apply setLIntegral_congr_fun (hs.beforeMenu_le t _ hB)
      intro x _
      change ENNReal.ofReal (p.mass (leftRow k i.1) *
        logit β (pathValue X κ v₀ t x) (leftRow k i.1).val (.inl i.2.val)) =
        ENNReal.ofReal (mass p) * g x
      rw [mass_leftRow, logit_left, mul_assoc, ENNReal.ofReal_mul (mass_pos p).le]
    _ = _ := by
      apply setLIntegral_congr_fun_ae ((hs.beforeMenu_le t _ hB).inter (hs.menuMeasurable t hm))
      filter_upwards [sample_explained hs] with x hx
      intro hxB
      dsimp only [g]
      rw [core_path κ v₀ hx, hn x hxB.1]

theorem core_incidence :
    Objective.IncidenceLaw (core p).tree β (corePrior κ) (left v₀) (coreCells X) P := by
  let : MeasurableSpace (Objective.Arms (enlarged p)) := ‹MeasurableSpace (Cell k)›
  let := hs.armDiscrete
  refine ⟨Calendar.retained_measurable mark hs.armMeasurable, ?_⟩
  intro n i H hH
  apply Calendar.partition (f := mark) (X := X.arm) hs.armMeasurable (core_unbounded hs) hH i
  intro t
  exact retained_event hs i ((Objective.armInfo_le (enlarged p) X t) _
    (Calendar.history_trace mark X.arm hH t)) (fun _ hx => hx.2)

theorem core_sampling :
    ObjectiveSampling (Objective.canonical (core p).tree) (Objective.rewards (core p).tree)
      (coreDraws p X) P β (corePrior κ) (left v₀) := by
  let := core_discrete (core p).tree
  exact Objective.sampling_of_incidence (core p).tree (core_incidence hs)

/-- Repeated projected states between retained dates introduce no additional
subsequential limits and lose none. -/
theorem observed_limits :
    ∀ᵐ x ∂P, subsequentialLimits (observedPair X κ v₀ x) =
      liftJoint p '' subsequentialLimits
        (observedPair (coreDraws p X) (corePrior κ) (left v₀) x) := by
  filter_upwards [sample_explained hs, observed_extras hs, core_unbounded hs]
    with x hx he hi
  rw [he.discrete, observed_projection κ v₀ hx]
  exact congrArg (fun K => liftJoint p '' K)
    (Calendar.limits_count (f := mark) (x := fun t => X.arm t x) hi _)

end CQL.Embedding
