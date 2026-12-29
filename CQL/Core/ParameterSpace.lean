module

public import CQL.Core.ChoiceProfile
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fixed-support coordinates

Appendix B, lines 717–731, 810–820 and 822–829 (PDF pp. 55–57).
Restricting each choice row to its available classes gives a product of simplices.
For parameter coordinates, omit one supported menu probability and recover it from the sum.
-/

@[expose] public section

noncomputable section

namespace CQL

open Convexity

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The product of standard simplices on the available classes of each supported row. -/
abbrev MenuSimplices (H : MenuSupport S) := (ω : Menu H) → StdSimplex ℝ {s : S // s ∈ ω.val}

def profileToSimplices {H : MenuSupport S} (q : ChoiceProfile H) : MenuSimplices H :=
  fun ω => {
    weights := Finsupp.equivFunOnFinite.symm (fun s => q.val ω s.val)
    nonneg := fun s => by simpa using q.nonneg ω s.val
    total := by
      simpa [Finsupp.sum_fintype, Finset.sum_attach] using q.sum_row ω }

def profileOfSimplices {H : MenuSupport S} (p : MenuSimplices H) : ChoiceProfile H :=
  ⟨fun ω s => if hs : s ∈ ω.val then (p ω).weights ⟨s, hs⟩ else 0, by
    intro ω
    refine ⟨fun s => ?_, fun s hs => by simp [hs], ?_⟩
    · by_cases hs : s ∈ ω.val <;> simp [hs]
    · rw [← Finset.sum_coe_sort]
      simpa using (p ω).total_of_fintype⟩

/-- The restriction to available coordinates and the inverse row-wise zero extension are continuous. -/
def choiceProfileHomeomorph (H : MenuSupport S) : ChoiceProfile H ≃ₜ MenuSimplices H where
  toFun := profileToSimplices
  invFun := profileOfSimplices
  left_inv q := by
    apply Subtype.ext
    funext ω s
    by_cases hs : s ∈ ω.val <;> simp [profileOfSimplices, profileToSimplices, hs, q.of_notMem]
  right_inv p := by
    funext ω
    apply StdSimplex.ext
    ext s
    simp [profileOfSimplices, profileToSimplices]
  continuous_toFun := by
    apply continuous_pi
    intro ω
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro s
    change Continuous fun q : ChoiceProfile H => q.val ω s.val
    exact (continuous_apply s.val).comp ((continuous_apply ω).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro ω
    apply continuous_pi
    intro s
    change Continuous fun p : MenuSimplices H => if hs : s ∈ ω.val then (p ω).weights ⟨s, hs⟩ else 0
    by_cases hs : s ∈ ω.val
    · simp only [dite_eq_left hs]
      have hev : Continuous fun p : MenuSimplices H => p ω := continuous_apply ω
      exact (StdSimplex.continuous_weights_apply ℝ (⟨s, hs⟩ : {r : S // r ∈ ω.val})).comp hev
    · simpa only [dite_eq_right hs] using (continuous_const : Continuous fun _ : MenuSimplices H => (0 : ℝ))

instance choiceProfileCompactSpace (H : MenuSupport S) : CompactSpace (ChoiceProfile H) :=
  (choiceProfileHomeomorph H).symm.compactSpace


variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Free probability coordinates after omitting one member of a finite index set. -/
abbrev SimplexIndex (I : Type*) [Fintype I] := Fin (Fintype.card I - 1)

/-- Enumerate the indices other than the omitted index. -/
def otherIndexEquiv (base : I) : SimplexIndex I ≃ {i : I // i ≠ base} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl (· = base), Fintype.card_subtype_eq])).symm

def simplexCoordinates (base : I) (p : I → ℝ) (j : SimplexIndex I) : ℝ :=
  p (otherIndexEquiv base j).val

def restoreSimplexCoordinates (base : I) (x : SimplexIndex I → ℝ) (i : I) : ℝ :=
  if hi : i = base then 1 - ∑ j, x j else x ((otherIndexEquiv base).symm ⟨i, hi⟩)

theorem base_add_sum_simplexCoordinates (base : I) (p : I → ℝ) :
    p base + ∑ j, simplexCoordinates base p j = ∑ i, p i := by
  have h := (otherIndexEquiv base).sum_comp (fun j => p j.val)
  unfold simplexCoordinates
  rw [h]
  simpa using Fintype.sum_subtype_add_sum_subtype (· = base) p

@[simp] theorem simplexCoordinates_restore (base : I) (x : SimplexIndex I → ℝ) :
    simplexCoordinates base (restoreSimplexCoordinates base x) = x := by
  funext j
  simp [simplexCoordinates, restoreSimplexCoordinates, (otherIndexEquiv base j).property]

@[simp] theorem sum_restoreSimplexCoordinates (base : I) (x : SimplexIndex I → ℝ) :
    ∑ i, restoreSimplexCoordinates base x i = 1 := by
  rw [← base_add_sum_simplexCoordinates base, simplexCoordinates_restore]
  simp [restoreSimplexCoordinates]

@[simp] theorem restore_simplexCoordinates (base : I) (p : I → ℝ) (hp : ∑ i, p i = 1) :
    restoreSimplexCoordinates base (simplexCoordinates base p) = p := by
  funext i
  by_cases hi : i = base
  · subst i
    rw [restoreSimplexCoordinates, dite_eq_left rfl, ← hp, ← base_add_sum_simplexCoordinates base p,
      add_sub_cancel_right]
  · simp [restoreSimplexCoordinates, hi, simplexCoordinates]

def simplexChartDomain (I : Type*) [Fintype I] : Set (SimplexIndex I → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1}

theorem isOpen_simplexChartDomain (I : Type*) [Fintype I] : IsOpen (simplexChartDomain I) := by
  have h : simplexChartDomain I = (⋂ j, {x : SimplexIndex I → ℝ | 0 < x j}) ∩ {x | ∑ j, x j < 1} := by
    ext x
    simp [simplexChartDomain]
  rw [h]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)

def simplexChart (base : I) : PositiveSimplex I ≃ₜ ↥(simplexChartDomain I) where
  toFun p := ⟨simplexCoordinates base p.val, fun j => p.property.1 _,
    (lt_add_of_pos_left _ (p.property.1 base)).trans_eq
      ((base_add_sum_simplexCoordinates base p.val).trans p.property.2)⟩
  invFun x := ⟨restoreSimplexCoordinates base x.val, fun i => by
    by_cases hi : i = base
    · simpa only [restoreSimplexCoordinates, dite_eq_left hi] using sub_pos.mpr x.property.2
    · simpa only [restoreSimplexCoordinates, dite_eq_right hi] using x.property.1 ((otherIndexEquiv base).symm ⟨i, hi⟩),
    sum_restoreSimplexCoordinates base x.val⟩
  left_inv p := Subtype.ext (restore_simplexCoordinates base p.val p.property.2)
  right_inv x := Subtype.ext (simplexCoordinates_restore base x.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (otherIndexEquiv base j).val).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i = base
    · simp only [restoreSimplexCoordinates, dite_eq_left hi]
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).comp continuous_subtype_val)
    · simp only [restoreSimplexCoordinates, dite_eq_right hi]
      exact (continuous_apply _).comp continuous_subtype_val

/-- The subspace topology of the positive mass simplex times the real incidence array. -/
instance parametersTopologicalSpace (H : MenuSupport S) : TopologicalSpace (Parameters H) :=
  .induced (parametersEquivProd H) inferInstance

def parametersHomeomorphProd (H : MenuSupport S) :
    Parameters H ≃ₜ PositiveSimplex (Menu H) × (Incidence H → ℝ) :=
  (parametersEquivProd H).toHomeomorphOfIsInducing ⟨rfl⟩

abbrev ParameterCoordinates (H : MenuSupport S) := (SimplexIndex (Menu H) → ℝ) × (Incidence H → ℝ)

def parameterChartDomain (H : MenuSupport S) : Set (ParameterCoordinates H) :=
  simplexChartDomain (Menu H) ×ˢ Set.univ

theorem isOpen_parameterChartDomain (H : MenuSupport S) : IsOpen (parameterChartDomain H) :=
  (isOpen_simplexChartDomain (Menu H)).prod isOpen_univ

/-- An open affine chart for the entire fixed-support parameter space. -/
def parameterChart {H : MenuSupport S} (base : Menu H) : Parameters H ≃ₜ ↥(parameterChartDomain H) :=
  (parametersHomeomorphProd H).trans
    (((simplexChart base).prodCongr (Homeomorph.Set.univ _).symm).trans
      (Homeomorph.Set.prod _ _).symm)

/-- Number the retained menu probabilities and keep every incidence payoff. -/
def parameterCoordinates {H : MenuSupport S} (base : Menu H) (p : Parameters H) : ParameterCoordinates H :=
  (parameterChart base p).val

@[simp] theorem parameterCoordinates_apply {H : MenuSupport S} (base : Menu H) (p : Parameters H) :
    parameterCoordinates base p = (simplexCoordinates base p.mass, p.payoff) := rfl

theorem finrank_parameterCoordinates (H : MenuSupport S) :
    Module.finrank ℝ (ParameterCoordinates H) = Fintype.card (Menu H) - 1 + Fintype.card (Incidence H) := by
  simp [ParameterCoordinates, SimplexIndex, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

theorem simplexIndex_card_of_one_menu {H : MenuSupport S} (h : Fintype.card (Menu H) = 1) :
    Fintype.card (SimplexIndex (Menu H)) = 0 := by simp [SimplexIndex, h]

theorem mass_of_one_menu {H : MenuSupport S} (p : Parameters H) (h : Fintype.card (Menu H) = 1)
    (ω : Menu H) : p.mass ω = 1 := by
  obtain ⟨center, hc⟩ := Fintype.card_eq_one_iff.mp h
  have heq : ∀ ν : Menu H, ν = ω := fun ν => (hc ν).trans (hc ω).symm
  rw [← p.sum_mass]
  exact (Finset.sum_eq_single ω (fun ν _ hne => (hne (heq ν)).elim) (by simp)).symm

open MeasureTheory

/-- The transition extends to an affine map on the whole coordinate vector space. -/
def parameterTransition {H : MenuSupport S} (source target : Menu H)
    (x : ParameterCoordinates H) : ParameterCoordinates H :=
  (simplexCoordinates target (restoreSimplexCoordinates source x.1), x.2)

@[simp] theorem parameterTransition_coordinates {H : MenuSupport S} (source target : Menu H)
    (p : Parameters H) : parameterTransition source target (parameterCoordinates source p) =
      parameterCoordinates target p := by
  change (simplexCoordinates target (restoreSimplexCoordinates source (simplexCoordinates source p.mass)),
    p.payoff) = (simplexCoordinates target p.mass, p.payoff)
  rw [restore_simplexCoordinates source p.mass p.sum_mass]

private theorem differentiable_parameterTransition {H : MenuSupport S} (source target : Menu H) :
    Differentiable ℝ (parameterTransition source target) := by
  apply Differentiable.prodMk _ differentiable_snd
  apply differentiable_pi.mpr
  intro j
  change Differentiable ℝ fun x : ParameterCoordinates H =>
    restoreSimplexCoordinates source x.1 (otherIndexEquiv target j).val
  by_cases h : (otherIndexEquiv target j).val = source
  · simp only [restoreSimplexCoordinates, dite_eq_left h]
    fun_prop
  · simp only [restoreSimplexCoordinates, dite_eq_right h]
    fun_prop

/-- Lebesgue null sets of parameters agree for every choice of omitted menu probability. -/
theorem parameterCoordinates_null_iff {H : MenuSupport S} (a b : Menu H) (A : Set (Parameters H)) :
    volume (parameterCoordinates a '' A) = 0 ↔ volume (parameterCoordinates b '' A) = 0 := by
  have : (volume : Measure (ParameterCoordinates H)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have forward (source target : Menu H) (h : volume (parameterCoordinates source '' A) = 0) :
      volume (parameterCoordinates target '' A) = 0 := by
    have heq : parameterTransition source target '' (parameterCoordinates source '' A) =
        parameterCoordinates target '' A := by
      rw [Set.image_image]
      simp only [parameterTransition_coordinates]
    rw [← heq]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiable_parameterTransition source target).differentiableOn h
  exact ⟨forward a b, forward b a⟩

/-- Full measure on a fixed support is measured in affine coordinates of its probability simplex. -/
def ParameterNull {H : MenuSupport S} (A : Set (Parameters H)) : Prop :=
  ∃ base : Menu H, volume (parameterCoordinates base '' A) = 0

theorem parameterNull_iff {H : MenuSupport S} (base : Menu H) (A : Set (Parameters H)) :
    ParameterNull A ↔ volume (parameterCoordinates base '' A) = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    exact (parameterCoordinates_null_iff b base A).mp hb
  · exact fun h => ⟨base, h⟩

/-- Main Theorem 1, footnote at lines 517–528 (p. 14): one comeager set of full affine measure. -/
def Generically {H : MenuSupport S} (property : Parameters H → Prop) : Prop :=
  ∃ good : Set (Parameters H), good ∈ residual (Parameters H) ∧
    ParameterNull goodᶜ ∧ ∀ p ∈ good, property p

end CQL
