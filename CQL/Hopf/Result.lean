module

public import CQL.Hopf.Classification
public import CQL.Hopf.Normalization

/-! # Supercritical Hopf bifurcation for Theorem E.1(iv) -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

theorem printed_radiusSq (p : Pair) : radiusSq p = (xy p).1^2 + (xy p).2^2 := by
  change (p.1-1/2)^2 + (2*(p.2-1/2)-(p.1-1/2))^2/3 =
    (p.1-1/2)^2 + ((2*(p.2-1/2)-(p.1-1/2))/omega)^2
  rw [div_pow,omega_sq]

/-- The polar motion in the printed coordinates is measured per unit
learning time. The radius is corrected by terms of orders two and three
and the critical radial speed divided by u³ tends uniformly to −97/27. -/
structure CriticalForm : Prop where
  planar_norm : ∀ p, radiusSq p = (xy p).1^2 + (xy p).2^2
  direction : ∀ n ∈ unit, (xyDirection n).1^2 + (xyDirection n).2^2 = 1
  physical : ∀ n u, xy (point 1 n u) = shape n u • xyDirection n
  linear : ∀ β : Sensitivity, (β:ℝ) = 8 → ∀ p,
    xyVelocity (fderiv ℝ (planarDrift β) center (p-center)) =
      (-√3 * (xy p).2,√3 * (xy p).1)
  cubic : ∀ β : Sensitivity, (β:ℝ) = 8 → ∀ ε > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n ∈ unit, 0 < shape n u ∧ 0 < dr 1 n u ∧
      |shape n u / u - 1| < ε ∧ |radialCoefficient n u - (-(97/27))| < ε ∧
      ∃ c : ℝ, planarDrift β (point 1 n u) =
        motion 1 n u c (u^3 * radialCoefficient n u)

theorem critical_form : CriticalForm :=
  ⟨printed_radiusSq,fun _ => printed_unit,printed_point,fun _ => printed_linear,
    fun _ h _ he => printed_cubic h he⟩

/-- The crossing, critical coefficient, exact scaled equation and shrinking
family are supplemented by exclusion on the left and at the threshold,
and by local uniqueness up to the image of the orbit on the right. -/
theorem supercritical_hopf : Crossing ∧ CriticalForm ∧ RadialForm ∧
    Emerging AttractingCycle ∧ LocalClassification :=
  ⟨crossing,critical_form,radial_form,emerging_cycles,local_classification⟩

end CQL.Cycling.Hopf
