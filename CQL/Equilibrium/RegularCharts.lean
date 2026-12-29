module

public import CQL.Equilibrium.PayoffGenericity
public import Mathlib.Order.Filter.CountableInter

/-!
# Generic regularity in the full parameter chart

A single comeager set of full affine measure works for any prescribed
countable list of sensitivities. The list can include zero, and this
construction also allows the zero-dimensional probability simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity.Family
open Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} (P : Family H)

abbrev Data := PositiveSimplex (Menu H) × P.space

abbrev Chart := (SimplexIndex (Menu H) → ℝ) × P.space

def coords (base : Menu H) : P.Data → P.Chart :=
  Prod.map (fun x => (simplexChart base x).val) id

theorem coords_open (base : Menu H) : Topology.IsOpenEmbedding (P.coords base) :=
  ((isOpen_simplexChartDomain (Menu H)).isOpenEmbedding_subtypeVal.comp
    (simplexChart base).isOpenEmbedding).prodMap (.id)

def tree (x : P.Data) : ReducedTree S := ⟨H,P.table x.1 x.2⟩

def Generic (B : Set P.Data) : Prop :=
  B ∈ residual P.Data ∧ ∀ (base : Menu H) (μ : Measure P.space) [μ.IsAddHaarMeasure],
    (volume.prod μ) (P.coords base '' Bᶜ) = 0

def good (β : Sensitivity) := {x : P.Data | Regular (P.tree x) β}

theorem generic_regular (β : Sensitivity) : P.Generic (P.good β) := by
  have hg : IsGδ (P.good β) := (regular_isGδ H β).preimage P.continuous_table
  constructor
  · apply residual_of_dense_Gδ hg
    rintro ⟨m,p⟩
    have d : Dense (P.fixed m β) := Measure.dense_of_ae (P.fixed_ae m β Measure.addHaar)
    have c : Continuous (fun q : P.space => (m,q)) := continuous_const.prodMk continuous_id
    exact c.continuousWithinAt.mem_closure (d p) (fun _ hp => hp)
  · intro base μ hμ
    have em := P.coords_open base
    refine Measure.measure_prod_null_of_ae_null
      (em.measurableEmbedding.measurableSet_image' hg.measurableSet.compl) (.of_forall ?_)
    intro z
    by_cases hz : z ∈ simplexChartDomain (Menu H)
    · let m := (simplexChart base).symm ⟨z,hz⟩
      have e (q : P.space) : P.coords base (m,q) = (z,q) := by simp [coords,m]
      refine measure_mono_null (t := (P.fixed m β)ᶜ) ?_ (ae_iff.mp (P.fixed_ae m β μ))
      rintro q ⟨x,hx,he⟩
      have ex : x = (m,q) := em.injective (he.trans (e q).symm)
      subst x
      exact hx
    · have he : Prod.mk z ⁻¹' (P.coords base '' (P.good β)ᶜ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro q ⟨x,_,e⟩
        have eq : (simplexChart base x.1).val = z := congrArg Prod.fst e
        exact hz (eq ▸ (simplexChart base x.1).property)
      change μ (Prod.mk z ⁻¹' (P.coords base '' (P.good β)ᶜ)) = 0
      rw [he,measure_empty]

theorem generic_countable {I : Type*} [Countable I] (β : I → Sensitivity) :
    P.Generic {x | ∀ i, Regular (P.tree x) (β i)} := by
  have eg : {x | ∀ i, Regular (P.tree x) (β i)} = ⋂ i, P.good (β i) := by ext; simp [good]
  rw [eg]
  constructor
  · exact countable_iInter_mem.mpr fun i => (P.generic_regular (β i)).1
  · intro base μ hμ
    rw [Set.compl_iInter,Set.image_iUnion]
    exact measure_iUnion_null fun i => (P.generic_regular (β i)).2 base μ

end CQL.Regularity.Family
