module

public import CQL.PeriodRegion.Oriented
public import CQL.PeriodRegion.Flow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The oriented complex coordinate on either section

The derivative of the imaginary coordinate at the hit is one.
Normalize by the signed transverse velocity, without requiring
a particular orientation of the orbit.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology

variable {γ : ℝ → Plane} {F : Plane → Plane} {x : Plane}
  {L : ℝ → Plane} {u : ℝ}

theorem chart_exists (ht : TransverseAxis F (γ 0) L u)
    (hd : HasDerivAt γ (F (γ 0)) 0) :
    Continuous L ∧ L u = γ 0 ∧
    ∃ φ : Plane → ℂ, Continuous φ ∧ Function.Injective φ ∧ φ (γ 0) = 0 ∧
      (∀ r, φ (L r) = ((r-u : ℝ) : ℂ)) ∧ HasDerivAt (fun t => (φ (γ t)).im) 1 0 := by
  rcases ht with ⟨rfl,rfl,hv⟩ | ⟨rfl,rfl,hv⟩
  · let φ : Plane → ℂ := fun z => ⟨z.1-(γ 0).1,(z.2-(γ 0).2)/(F (γ 0)).2⟩
    refine ⟨by fun_prop,rfl,φ,?_,?_,?_,?_,?_⟩
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun z : Plane => (z.1-(γ 0).1,(z.2-(γ 0).2)/(F (γ 0)).2)) by fun_prop)
    · intro z w he
      have ha : z.1-(γ 0).1 = w.1-(γ 0).1 := congrArg Complex.re he
      have hb : (z.2-(γ 0).2)/(F (γ 0)).2 = (w.2-(γ 0).2)/(F (γ 0)).2 := congrArg Complex.im he
      exact Prod.ext (sub_left_inj.mp ha) (sub_left_inj.mp ((div_left_inj₀ hv).mp hb))
    · apply Complex.ext <;> simp [φ]
    · intro t
      apply Complex.ext <;> simp [φ]
    · have h : HasDerivAt (fun t => (γ t).2) (F (γ 0)).2 0 := by
        have h0 := hasFDerivAt_snd.comp_hasDerivAt 0 hd
        exact h0
      exact ((h.sub_const (γ 0).2).div_const (F (γ 0)).2).congr_deriv (div_self hv)
  · let φ : Plane → ℂ := fun z => ⟨z.2-(γ 0).2,(z.1-(γ 0).1)/(F (γ 0)).1⟩
    refine ⟨by fun_prop,rfl,φ,?_,?_,?_,?_,?_⟩
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun z : Plane => (z.2-(γ 0).2,(z.1-(γ 0).1)/(F (γ 0)).1)) by fun_prop)
    · intro z w he
      have ha : z.2-(γ 0).2 = w.2-(γ 0).2 := congrArg Complex.re he
      have hb : (z.1-(γ 0).1)/(F (γ 0)).1 = (w.1-(γ 0).1)/(F (γ 0)).1 := congrArg Complex.im he
      exact Prod.ext (sub_left_inj.mp ((div_left_inj₀ hv).mp hb)) (sub_left_inj.mp ha)
    · apply Complex.ext <;> simp [φ]
    · intro t
      apply Complex.ext <;> simp [φ]
    · have h : HasDerivAt (fun t => (γ t).1) (F (γ 0)).1 0 := by
        have h0 := hasFDerivAt_fst.comp_hasDerivAt 0 hd
        exact h0
      exact ((h.sub_const (γ 0).1).div_const (F (γ 0)).1).congr_deriv (div_self hv)

end CQL.PeriodRegion
