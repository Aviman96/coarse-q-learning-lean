module

public import CQL.ExceptionalArcs.Weights
public import CQL.Equilibrium.CountableFibers
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Functional transcendence of sensitivity on equilibrium arcs

December 24, lines 2841–2858. Fix any countable list of real constants
including the model coefficients. Algebraicity of b over those constants
and the scaled exponentials implies the same algebraicity for all coordinates
of u. The proved differential obstruction bounds the possible tuples.
Each tuple permits at most countably many algebraic b and determines v.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open ExpTangent Set Filter Metric
open scoped Topology
variable {S : Type*}

def realField (B : Set ℝ) (u : Valuation S) : Subfield ℝ :=
  Subfield.closure (B ∪ range (weights u))

open Cardinal in
theorem realField_countable [Fintype S] {B : Set ℝ} (hB : B.Countable) (u : Valuation S) :
    Countable (realField B u) := by
  apply mk_le_aleph0_iff.mp
  exact (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (hB.union (countable_range (weights u))).le_aleph0 le_rfl)

variable [Fintype S] [DecidableEq S] (T : ReducedTree S)

def algebraicPairs (B : Set ℝ) : Set (Sensitivity × Valuation S) :=
  {p | IsSVE T p.1 p.2 ∧ IsAlgebraic (realField B (scaled p.1 p.2)) (p.1 : ℝ)}

theorem algebraic_pairs_countable {B : Set ℝ} (hB : B.Countable)
    (hp : parameters T 1 ⊆ B) : (algebraicPairs T B).Countable := by
  let U := {u : Valuation S | ∀ i, IsAlgebraic (realField B u) (u i)}
  have hu : U.Countable := countable_exp_algebraic_locus (field_obstruction S) B hB
  let A (u : Valuation S) := {β : Sensitivity | IsAlgebraic (realField B u) (β : ℝ)}
  have ha (u : Valuation S) : (A u).Countable := by
    let _ := realField_countable hB u
    exact (Algebraic.countable (realField B u) ℝ).preimage NNReal.coe_injective
  apply (hu.biUnion (fun u _ => (ha u).image (fun β => (β,assessment T 1 u)))).mono
  rintro ⟨β,v⟩ ⟨hv,hb⟩
  let u := scaled β v
  have he : assessment T 1 u = v :=
    (recover_scaled T β v).trans (show v = assessment T β v from hv).symm
  have hsub : coefficients T u ≤ realField B u :=
    Subfield.closure_mono (union_subset_union_left _ hp)
  have hc : u ∈ U := by
    intro i
    have hm : v i ∈ realField B u := by
      have h := hsub (assessment_mem T u i)
      rwa [he] at h
    exact hb.mul (isAlgebraic_algebraMap (A := ℝ) (⟨v i,hm⟩ : realField B u))
  exact mem_biUnion hc ⟨β,hb,Prod.ext rfl he⟩

/-- An analytic arc in the ordinary graph. The real sensitivity coordinate
is analytic. Parameterizing admissible sensitivities by their subtype also
allows an arc that meets zero. -/
structure Arc (I : Set ℝ) (β : ℝ → Sensitivity) (v : ℝ → Valuation S) : Prop where
  isOpen : IsOpen I
  connected : IsPreconnected I
  analytic : AnalyticOnNhd ℝ (fun t => ((β t : ℝ),v t)) I
  nonconstant : ((fun t => ((β t : ℝ),v t)) '' I).Nontrivial
  equilibrium : ∀ t ∈ I, IsSVE T (β t) (v t)

variable {T} {I : Set ℝ} {β : ℝ → Sensitivity} {v : ℝ → Valuation S}

/-- A countable set cannot contain even the germ of the image of the arc. -/
theorem Arc.avoids_countable (h : Arc T I β v)
    {A : Set (Sensitivity × Valuation S)} (ha : A.Countable) {t : ℝ} (ht : t ∈ I) :
    ∃ᶠ s in 𝓝 t, (β s,v s) ∉ A := by
  let γ (s : ℝ) := ((β s : ℝ),v s)
  by_contra hn
  have hm : ∀ᶠ s in 𝓝 t, (β s,v s) ∈ A :=
    (not_frequently.mp hn).mono fun _ hs => not_not.mp hs
  obtain ⟨r,hr,hsub⟩ := Metric.eventually_nhds_iff.mp ((h.isOpen.eventually_mem ht).and hm)
  have hi : ball t r ⊆ I := fun _ hx => (hsub hx).1
  have hs : (γ '' ball t r).Subsingleton := by
    apply (ha.image fun x => ((x.1 : ℝ),x.2)).isTotallyDisconnected _
      _ ((convex_ball t r).isPreconnected.image γ (h.analytic.continuousOn.mono hi))
    rintro _ ⟨s,hx,rfl⟩
    exact ⟨(β s,v s),(hsub hx).2,rfl⟩
  have he : γ =ᶠ[𝓝 t] (fun _ => γ t) := by
    filter_upwards [ball_mem_nhds t hr] with s hst
    exact hs (mem_image_of_mem _ hst) (mem_image_of_mem _ (mem_ball_self hr))
  have hall : EqOn γ (fun _ => γ t) I :=
    h.analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const h.connected ht he
  apply h.nonconstant.not_subsingleton
  rintro _ ⟨s,hs,rfl⟩ _ ⟨q,hq,rfl⟩
  exact (hall hs).trans (hall hq).symm

/-- The extra constants B can be chosen after the arc and before t.
No rank or variation condition on the coordinates of the scaled tuple is needed. -/
theorem Arc.frequently_transcendental (h : Arc T I β v) {B : Set ℝ}
    (hB : B.Countable) {t : ℝ} (ht : t ∈ I) :
    ∃ᶠ s in 𝓝 t, Transcendental (realField (parameters T 1 ∪ B) (scaled (β s) (v s)))
      (β s : ℝ) := by
  have hc := algebraic_pairs_countable T ((parameters_finite T 1).countable.union hB)
    subset_union_left
  exact ((h.avoids_countable hc ht).and_eventually (h.isOpen.eventually_mem ht)).mono
    fun s hs hbad => hs.1 ⟨h.equilibrium s hs.2,hbad⟩

theorem Arc.no_fixed_sensitivity (h : Arc T I β v) (b : Sensitivity) {t : ℝ} (ht : t ∈ I) :
    ∃ᶠ s in 𝓝 t, β s ≠ b := by
  have hc := (countable_sveSet T b).image (fun w => (b,w))
  apply ((h.avoids_countable hc ht).and_eventually (h.isOpen.eventually_mem ht)).mono
  intro s hs he
  have hv := h.equilibrium s hs.2
  rw [he] at hv
  exact hs.1 ⟨v s,hv,Prod.ext he.symm rfl⟩

end CQL.ExceptionalArcs
