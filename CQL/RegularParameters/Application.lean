module

public import CQL.RegularParameters.Curve
public import CQL.RegularParameters.Encoding

/-!
# Regular values of the parameter projection

December 24, Appendix B, physical page 63, lines 2931–2956. The ordinary
generic fold result majorizes the critical values in each regime. The
dimension and category conclusions apply to the exact critical values,
via their own exponential equations. Sensitivity is never fixed in
advance in the null-set assertions.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds CQL.Orientation Set Function MeasureTheory

universe u

variable {S J : Type u} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem fixed_null (m : PositiveSimplex (Menu H)) : volume (fixedRegime m).bad = 0 := by
  refine measure_mono_null (t := (fixed m)ᶜ) ?_ (ae_iff.mp (fixed_ae m volume))
  intro π hπ hg
  exact (fixedRegime m).outside (p := π) m.property.1 hg hπ

theorem joint_recover (base : Menu H) {p : ParameterCoordinates H}
    (hp : p ∈ (jointRegime base).domain) :
    parameterCoordinates base ((jointRegime base).parameters hp) = p :=
  Prod.ext (simplexCoordinates_restore base p.1) rfl

theorem joint_mem (base : Menu H) (p : Parameters H) :
    parameterCoordinates base p ∈ (jointRegime base).domain := by
  rw [joint_domain]
  exact (parameterChart base p).property

theorem joint_restore (base : Menu H) (p : Parameters H) :
    (jointRegime base).parameters (joint_mem base p) = p :=
  (parameterChart base).injective (Subtype.ext (joint_recover base (joint_mem base p)))

theorem joint_null (base : Menu H) : volume (jointRegime base).bad = 0 := by
  refine measure_mono_null (t := parameterCoordinates base '' (goodSet H)ᶜ)
    ?_ (good_null H base)
  intro p hp
  have hd : p ∈ (jointRegime base).domain := ((jointRegime base).bad_iff.mp hp).choose
  exact ⟨(jointRegime base).parameters hd,fun hg => (jointRegime base).outside hd hg hp,
    joint_recover base hd⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem Regime.RegularFiber.rank_at {r : Regime H P} {p : P} {hp : p ∈ r.domain}
    (h : r.RegularFiber hp) (β : Sensitivity) (v : Valuation S) (hv : IsSVE (r.tree hp) β v) :
    Surjective (fderiv ℝ (equation (r.tree hp)) (v,(β:ℝ))) := by
  by_contra hn
  exact (r.regularFiber_iff hp).mp h (r.bad_iff.mpr ⟨hp,β,v,(equation_iff _ _ _).mpr hv,hn⟩)

variable [MeasureSpace P] [Fintype J]

/-- All conclusions in a given affine chart. The indexing by `J` merely
lists its real coordinates. Nullity is measured on the chart itself. -/
structure Conclusion (r : Regime H P) (e : P ≃ₜ Space J) (d : ℕ) : Prop where
  parameter_dimension : Module.finrank ℝ P = d
  coordinates : Fintype.card J = d
  analytic : AnalyticOnNhd ℝ r.h r.ambientDomain
  shift : ∀ p ∈ r.domain, ∀ x c, r.h (p + r.shift c,x) = r.h (p,x) - c
  payoff : ∀ p ∈ r.domain, ∀ x, Surjective (fderiv ℝ (fun u => r.h (p + r.pay u,x)) 0)
  parameter : ∀ p ∈ r.domain, ∀ x, Surjective (fderiv ℝ (fun q => r.h (q,x)) p)
  chart : ∀ z ∈ r.manifold, FlatChart r.ambientDomain r.h z
  dimension : ∀ z ∈ r.manifold, Module.finrank ℝ (tangent r.h z) = d + 1
  rank_iff : ∀ (p : P) (hp : p ∈ r.domain) (x : Plane S),
    Surjective (projectionDerivative r.h (p,x)) ↔
      Surjective (fderiv ℝ (equation (r.tree hp)) x)
  exponential : IsTest (e '' r.bad)
  null : volume r.bad = 0
  nowhere_dense : IsNowhereDense r.bad
  lower : LowerDimension (e '' r.bad)
  closure_lower : LowerDimension (e '' closure r.bad)
  comeager : r.badᶜ ∈ _root_.residual P
  fibers : ∀ (p : P) (hp : p ∈ r.domain), r.RegularFiber hp ↔ p ∉ r.bad

private theorem conclusion [FiniteDimensional ℝ P] [(volume : Measure P).IsOpenPosMeasure]
    {r : Regime H P} {e : P ≃ₜ Space J} {d : ℕ}
    (hc : Module.finrank ℝ P = d) (hj : Fintype.card J = d)
    (ht : Test.DataTerms (rawInput r e)) (hn : volume r.bad = 0) : Conclusion r e d := by
  have he := bad_test ht
  obtain ⟨hd,hl,hl'⟩ := null_test e he hn
  exact ⟨hc,hj,fun z hz => r.analytic_h hz.1 z.2,
    fun _ hp x c => (r.translate hp x c).2,fun _ hp => r.payoff_onto hp,
    fun _ hp => r.parameter_onto hp,fun _ hz => r.chart hz,
    fun _ hz => (r.dimension hz).trans (congrArg (· + 1) hc),fun _ hp => r.regular_iff hp,
    he,hn,hd,hl,hl',hd.isMeagre,fun _ hp => r.regularFiber_iff hp⟩

/-- Each fixed positive mass vector has its own full-measure, comeager
set of incidence arrays with regular projection along the entire fiber. -/
theorem fixed_parameters (m : PositiveSimplex (Menu H)) :
    Conclusion (fixedRegime m) (Homeomorph.refl _) (Fintype.card (Incidence H)) :=
  conclusion (Module.finrank_fintype_fun_eq_card ℝ) rfl (fixed_terms m) (fixed_null m)

/-- The joint result uses the open simplex with any one probability omitted.
The same statement includes a single menu and no free mass coordinate. -/
theorem joint_parameters (base : Menu H) :
    Conclusion (jointRegime base) (jointArray H)
      (Fintype.card (Menu H) - 1 + Fintype.card (Incidence H)) := by
  have : (volume : Measure (ParameterCoordinates H)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact conclusion (finrank_parameterCoordinates H) (by simp [JointIndex,SimplexIndex])
    (joint_terms base) (joint_null base)

/-- The entire payoff space is the chart at fixed probabilities. -/
theorem generic_fixed (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, EmbeddedCurve ⟨H,table m π⟩ ∧
        ∀ (β : Sensitivity) v, IsSVE ⟨H,table m π⟩ β v →
          Surjective (fderiv ℝ (equation ⟨H,table m π⟩) (v,(β:ℝ))) := by
  have hc := fixed_parameters m
  refine ⟨_,hc.comeager,by rw [compl_compl,hc.null],?_⟩
  intro π hπ
  have hf := (hc.fibers π m.property.1).mpr hπ
  exact ⟨hf.curve,hf.rank_at⟩

/-- Pull back the same exceptional set to the relative parameter space. -/
theorem joint_relative (base : Menu H) :
    ParameterNull (parameterCoordinates base ⁻¹' (jointRegime base).bad) ∧
    IsNowhereDense (parameterCoordinates base ⁻¹' (jointRegime base).bad) := by
  let A := parameterCoordinates base ⁻¹' (jointRegime base).bad
  have he : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  have hc := joint_parameters base
  have hs : parameterCoordinates base '' A ⊆ (jointRegime base).bad := image_preimage_subset _ _
  refine ⟨⟨base,measure_mono_null hs hc.null⟩,?_⟩
  have hi : parameterCoordinates base '' interior (closure A) ⊆ closure (jointRegime base).bad :=
    (image_mono interior_subset).trans
      ((image_closure_subset_closure_image he.continuous).trans (closure_mono hs))
  have ho := interior_maximal hi (he.isOpenMap _ isOpen_interior)
  rw [show interior (closure (jointRegime base).bad) = ∅ from hc.nowhere_dense] at ho
  exact eq_empty_of_forall_notMem fun p hp => ho (mem_image_of_mem _ hp)

/-- The joint result on the original positive parameter space. -/
theorem generic_joint (base : Menu H) :
    Generically (fun p : Parameters H => (jointRegime base).RegularFiber (joint_mem base p)) := by
  obtain ⟨hn,hd⟩ := joint_relative base
  exact ⟨_,hd.isMeagre,by rwa [compl_compl],fun p hp =>
    ((joint_parameters base).fibers _ (joint_mem base p)).mpr hp⟩

end CQL.RegularParameters
