module

public import CQL.BlockDeterminants.VaryingBase
public import CQL.BlockDeterminants.Smooth

/-!
# Projection to incidence payoffs and joint parameters

The complement of the exceptional set is a countable intersection of
open tests. The argument at fixed masses works for every positive vector.
Fubini in the omitted-probability chart then gives joint nullity.
-/

@[expose] public section
noncomputable section
namespace CQL.BlockDeterminants
open Folds Set MeasureTheory Module Filter
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {a : Omitted H} {B : Set (Chart a)}

def exceptional (a : Omitted H) (B : Set (Chart a)) :=
  {p : Parameters H | ∃ x ∈ B, recover a (masses ⟨H,p⟩) x = p.payoff}

/-- Sufficient conditions on a simultaneous locus, including its
variation over the base, for both parameter conclusions. -/
structure Negligible (a : Omitted H) (B : Set (Chart a)) : Prop where
  compact_cover : IsSigmaCompact B
  singular : ∀ x ∈ B, determinant a x = 0
  slices : ∀ᵐ w : Plane S, ∀ i, volume (forget i '' (Prod.mk w ⁻¹' B)) = 0

theorem chart_dimension (a : Omitted H) :
    finrank ℝ (Chart a) = finrank ℝ (Incidence H → ℝ) + 1 := by
  simp only [Chart,Rows,Plane,finrank_prod,finrank_fintype_fun_eq_card,finrank_self]
  have h := free_card a
  omega

theorem Negligible.payoff_null (h : Negligible a B) (m : PositiveSimplex (Menu H)) :
    volume (recover a m '' B) = 0 := by
  have := plane_haar S
  exact varying_base_null volume (chart_dimension a) (determinant_separate a)
    (determinant_smooth a) (fun w => (determinant_zero a w).trans_ne one_ne_zero)
    (recover_differentiable a m) h.compact_cover h.singular h.slices

theorem Negligible.open_tests (h : Negligible a B) : IsGδ (exceptional a B)ᶜ := by
  obtain ⟨K,hK,he⟩ := h.compact_cover
  let C (n : ℕ) := {z : Parameters H × ↥(K n) |
    recover a (masses ⟨H,z.1⟩) z.2.val = z.1.payoff}
  have hc (n : ℕ) : IsClosed (Prod.fst '' C n) := by
    let _ := isCompact_iff_compactSpace.mp (hK n)
    apply isClosedMap_fst_of_compactSpace
    have hu := (parametersHomeomorphProd H).continuous.comp
      (continuous_fst (Y := ↥(K n)))
    exact isClosed_eq ((recover_continuous a).comp
      (hu.fst.prodMk (continuous_subtype_val.comp continuous_snd))) hu.snd
  have eq : exceptional a B = ⋃ n, Prod.fst '' C n := by
    ext p
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp (he.symm ▸ hx : x ∈ ⋃ n, K n)
      exact mem_iUnion.mpr ⟨n,⟨p,⟨x,hn⟩⟩,hp,rfl⟩
    intro hp
    obtain ⟨n,⟨q,y⟩,hy,rfl⟩ := mem_iUnion.mp hp
    exact ⟨y.val,he ▸ mem_iUnion.mpr ⟨n,y.property⟩,hy⟩
  rw [eq,compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hc n).isOpen_compl

theorem Negligible.section (h : Negligible a B) (m : PositiveSimplex (Menu H)) :
    ∀ᵐ π, table m π ∉ exceptional a B := by
  rw [ae_iff]
  refine measure_mono_null ?_ (h.payoff_null m)
  intro π hπ
  exact Classical.byContradiction hπ

theorem Negligible.residual (h : Negligible a B) :
    (exceptional a B)ᶜ ∈ _root_.residual (Parameters H) := by
  apply residual_of_dense_Gδ h.open_tests
  intro p
  let m := (parametersHomeomorphProd H p).1
  have hd : Dense (table m ⁻¹' (exceptional a B)ᶜ) := Measure.dense_of_ae (h.section m)
  exact (table_continuous m).continuousWithinAt.mem_closure (hd p.payoff) fun _ hx => hx

theorem Negligible.joint_null (h : Negligible a B) (base : Menu H) :
    volume (parameterCoordinates base '' exceptional a B) = 0 := by
  let : MeasurableSpace (Parameters H) := borel (Parameters H)
  let : BorelSpace (Parameters H) := ⟨rfl⟩
  have em : Topology.IsOpenEmbedding (parameterCoordinates base) :=
    (isOpen_parameterChartDomain H).isOpenEmbedding_subtypeVal.comp
      (parameterChart base).isOpenEmbedding
  have hm : MeasurableSet (exceptional a B) := by
    simpa only [compl_compl] using h.open_tests.measurableSet.compl
  change (volume.prod volume) (parameterCoordinates base '' exceptional a B) = 0
  refine Measure.measure_prod_null_of_ae_null
    (em.measurableEmbedding.measurableSet_image' hm) (.of_forall ?_)
  intro z
  by_cases hz : z ∈ simplexChartDomain (Menu H)
  · let m := (simplexChart base).symm ⟨z,hz⟩
    have e (π : Incidence H → ℝ) : parameterCoordinates base (table m π) = (z,π) := by
      change ((simplexChart base m).val,π) = _
      simp [m]
    refine measure_mono_null ?_ (h.payoff_null m)
    rintro π ⟨p,hp,he⟩
    have ex : p = table m π := em.injective (he.trans (e π).symm)
    subst p
    exact hp
  have he : Prod.mk z ⁻¹' (parameterCoordinates base '' exceptional a B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro π ⟨p,_,e⟩
    have hh : (simplexChart base (parametersHomeomorphProd H p).1).val = z :=
      congrArg Prod.fst e
    exact hz (hh ▸ (simplexChart base (parametersHomeomorphProd H p).1).property)
  change volume (Prod.mk z ⁻¹' (parameterCoordinates base '' exceptional a B)) = 0
  rw [he,measure_empty]

theorem Negligible.fixed (h : Negligible a B) {P : Parameters H → Prop}
    (hp : ∀ p, p ∉ exceptional a B → P p) (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, P (table m π) := by
  refine ⟨table m ⁻¹' (exceptional a B)ᶜ,
    residual_of_dense_Gδ (h.open_tests.preimage (table_continuous m))
      (Measure.dense_of_ae (h.section m)),ae_iff.mp (h.section m),fun _ hπ => hp _ hπ⟩

theorem Negligible.joint (h : Negligible a B) {P : Parameters H → Prop}
    (hp : ∀ p, p ∉ exceptional a B → P p) : Generically P := by
  obtain ⟨ω⟩ := H.nonempty_menu
  exact ⟨(exceptional a B)ᶜ,h.residual,⟨ω,by rw [compl_compl]; exact h.joint_null ω⟩,hp⟩

end CQL.BlockDeterminants
