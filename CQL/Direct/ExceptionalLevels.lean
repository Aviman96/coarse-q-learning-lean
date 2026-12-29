module

public import CQL.Equilibrium.SingularProjection
public import CQL.Projection.Projection

/-!
# Q-001, the exceptional sensitivity set

The countable intersection of regularity sets at the rational levels
excludes intervals in the projection of singular pairs. The direct
projection theorem proves finiteness. All functions use the original
class-shift argument on the restricted payoff family.
-/

@[expose] public section
noncomputable section
namespace CQL.Direct
open RealExp Regularity Set MeasureTheory Filter
universe u

variable {S : Type u} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The exceptional set is precisely the set admitting a singular fixed point. -/
theorem finite_singularLevels (h : RationalRegular T) :
    (singularLevels T).Finite := by
  have step := Projection.unary_projection S (singularTest T) (singularTest_term T)
  rw [← singularLevels_eq_projection] at step
  rcases step with hfin | ⟨a,b,hab,hs⟩
  · exact hfin
  · exact False.elim (singularLevels_no_interval T h hab hs)

def CofiniteRegularity : Prop :=
  ∃ B : Set ℝ, B.Finite ∧ B ⊆ Ioi 0 ∧
    ∀ β : Sensitivity, (β : ℝ) ∉ B → Regular T β ∧ (sveSet T β).Finite

theorem cofinite_regular (h : RationalRegular T) :
    CofiniteRegularity T := by
  refine ⟨singularLevels T,finite_singularLevels T h,singularLevels_pos T,?_⟩
  intro β hb
  have hr := not_not.mp (mt (mem_singularLevels T).mpr hb)
  exact ⟨hr,finite_of_regular T hr⟩

variable {H : MenuSupport S} (P : Family H)

theorem generic_cofinite_regular :
    P.Generic {x | CofiniteRegularity (P.tree x)} := by
  have sub : {x | RationalRegular (P.tree x)} ⊆ {x | CofiniteRegularity (P.tree x)} :=
    fun x => cofinite_regular (P.tree x)
  refine ⟨mem_of_superset (generic_rational P).1 sub,?_⟩
  intro base μ hμ
  exact measure_mono_null (Set.image_mono (compl_subset_compl.mpr sub))
    ((generic_rational P).2 base μ)

theorem generic_fixed_cofinite_regular (m : PositiveSimplex (Menu H)) :
    let G := {p : P.space | CofiniteRegularity ⟨H,P.table m p⟩}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  obtain ⟨hc,hm⟩ := generic_fixed_rational P m
  refine ⟨mem_of_superset hc (fun _ => cofinite_regular _),?_⟩
  intro μ hμ
  exact (hm μ).mono fun _ => cofinite_regular _

end CQL.Direct
