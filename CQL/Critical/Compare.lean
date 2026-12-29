module

public import CQL.Critical.Rates
public import CQL.Critical.Propagation

/-!
# Distinct critical roots have transverse sensitivity values

A coincidence with the same sensitivity gradient forces equality
of assessments on active rows, by differentiation. All other rows
are constant. The same action parameters and the equilibrium
equations then give equality of the valuations.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}
variable {T : ReducedTree S} {p : Action S} {x y : Plane S}
    {f k : Action S → Plane S}

theorem SectionAt.identify
    (hf : SectionAt (evaluate T) p x f) (hk : SectionAt (evaluate T) p y k)
    (hj : Good (residual (evaluate T) p.1 p.2)) (hp : Pivots T p)
    (hb : x.2 = y.2) (he : fderiv ℝ (Critical.level f) p = fderiv ℝ (Critical.level k) p) :
    x = y := by
  have hx : CriticalPoint (evaluate T) p x := hf.center ▸ hf.realizes.self_of_nhds
  have hy : CriticalPoint (evaluate T) p y := hk.center ▸ hk.realizes.self_of_nhds
  have hd := hx.singular
  rw [residual_det _ (analytic_evaluate T _).differentiableAt] at hd
  have hr : evaluate T x = evaluate T y := by
    funext i
    by_cases h : Active T.support i
    · exact hf.matching hk (analytic_evaluate T) hj (hp _ hx.scale hd i h) he
    exact constant_assessment h _ _
  have hex : x.1 = p.2 * evaluate T x + p.1 := sub_eq_zero.mp hx.root
  have hey : y.1 = p.2 * evaluate T y + p.1 := sub_eq_zero.mp hy.root
  exact Prod.ext (by rw [hex,hey,hr]) hb

theorem SectionAt.transverse
    (hf : SectionAt (evaluate T) p x f) (hk : SectionAt (evaluate T) p y k)
    (hj : Good (residual (evaluate T) p.1 p.2)) (hp : Pivots T p)
    (hb : x.2 = y.2) (hn : x ≠ y) :
    fderiv ℝ (Critical.level f - Critical.level k) p ≠ 0 := by
  have hh := hf.level.differentiableAt.hasFDerivAt.sub hk.level.differentiableAt.hasFDerivAt
  rw [hh.fderiv]
  exact fun he => hn (hf.identify hk hj hp hb (sub_eq_zero.mp he))

end CQL.Critical
