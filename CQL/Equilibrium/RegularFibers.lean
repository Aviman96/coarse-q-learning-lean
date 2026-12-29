module

public import CQL.Equilibrium.RegularCharts
public import CQL.Equilibrium.Existence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.DiscreteSubset

/-!
# Compact regular fibers and common rational tests

The derivative is the actual valuation derivative at fixed sensitivity.
The argument gives finiteness at each regular level, including zero.
It makes no finiteness assertion at a singular level.
-/
@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem regular_zero : Regular T 0 := by
  intro v _
  simp [RegularAt,normalizedJacobian,fderiv_assessment_zeroSensitivity,
    LinearMap.det_eq_zero_iff_ker_ne_bot]

theorem isolated {β : Sensitivity} {v : Valuation S}
    (hv : IsSVE T β v) (hr : RegularAt T β v) :
    ∃ U : Set (Valuation S), IsOpen U ∧ U ∩ sveSet T β = {v} := by
  let L := fderiv ℝ (normalizedDrift T β) v
  have inj : Function.Injective L.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp ?_
    by_contra hn
    exact hr (by rw [← fderiv_normalizedDrift_eq_normalizedJacobian]
                 exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt (normalizedDrift T β) (e : Valuation S →L[ℝ] Valuation S) v :=
    (contDiff_normalizedDrift T β).hasStrictFDerivAt (by simp)
  let F := strict.toOpenPartialHomeomorph (normalizedDrift T β)
  have mem : v ∈ F.source := strict.mem_toOpenPartialHomeomorph_source
  refine ⟨F.source,F.open_source,?_⟩
  ext w
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨h1,h2⟩
    exact F.injOn h1 mem (((normalizedDrift_eq_zero_iff T β w).mpr h2).trans
      ((normalizedDrift_eq_zero_iff T β v).mpr hv).symm)
  · rintro rfl
    exact ⟨mem,hv⟩

theorem finite_of_regular {β : Sensitivity} (h : Regular T β) :
    (sveSet T β).Finite :=
  (isCompact_sveSet T β).finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr
    fun _ hv => isolated T hv (h _ hv))

def rationalSensitivity (q : ℚ) : Sensitivity := ⟨max (q : ℝ) 0,le_max_right _ _⟩

def RationalRegular : Prop := ∀ q : ℚ, Regular T (rationalSensitivity q)

theorem rational_finite (h : RationalRegular T) (q : ℚ) :
    (sveSet T (rationalSensitivity q)).Finite :=
  finite_of_regular T (h q)

theorem generic_rational {H : MenuSupport S} (P : Family H) :
    P.Generic {x | RationalRegular (P.tree x)} := P.generic_countable rationalSensitivity

theorem generic_fixed_rational {H : MenuSupport S} (P : Family H)
    (m : PositiveSimplex (Menu H)) :
    let G := {p : P.space | RationalRegular ⟨H,P.table m p⟩}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  constructor
  · change ∀ᶠ p in residual P.space, ∀ q, Regular ⟨H,P.table m p⟩ (rationalSensitivity q)
    exact eventually_countable_forall.mpr fun q => P.fixed_residual m (rationalSensitivity q)
  · intro μ hμ
    change ∀ᵐ p ∂μ, ∀ q, Regular ⟨H,P.table m p⟩ (rationalSensitivity q)
    exact ae_all_iff.mpr fun q => P.fixed_ae m (rationalSensitivity q) μ

end CQL.Regularity
