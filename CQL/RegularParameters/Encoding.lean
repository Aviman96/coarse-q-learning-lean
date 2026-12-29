module

public import CQL.RegularParameters.Charts
public import CQL.RegularParameters.Equations

/-!
# Projection onto the actual parameter coordinates

A free parameter, a valuation, two vectors of the rank test, and one
witness per menu make up the unrestricted real coordinates. Sensitivity
is the nonnegative base of the term language. Its zero level contributes
no failures by the identity of the state derivative.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds RealExp CQL.Orientation Set

universe u

variable {S J : Type u} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev Inputs (H : MenuSupport S) (J : Type u) := J ⊕ S ⊕ S ⊕ S ⊕ Menu H

def rawInput (r : Regime H P) (e : P ≃ₜ Space J) (x : Domain (Inputs H J)) :=
  r.raw (e.symm (x.2 ∘ Sum.inl))

def test (r : Regime H P) (e : P ≃ₜ Space J) (x : Domain (Inputs H J)) : ℝ :=
  Test.system (rawInput r e x) x.1
    (fun i => x.2 (.inr (.inl i)))
    (fun i => x.2 (.inr (.inr (.inl i))))
    (fun i => x.2 (.inr (.inr (.inr (.inl i)))))
    (fun ω => x.2 (.inr (.inr (.inr (.inr ω)))))

theorem test_term {r : Regime H P} {e : P ≃ₜ Space J}
    (ht : Test.DataTerms (rawInput r e)) : Term (test r e) :=
  Test.system_term ht (fun i => Term.coord (I := Inputs H J) (.inr (.inl i)))
    (fun i => Term.coord (I := Inputs H J) (.inr (.inr (.inl i))))
    (fun i => Term.coord (I := Inputs H J) (.inr (.inr (.inr (.inl i)))))
    (fun ω => Term.coord (I := Inputs H J) (.inr (.inr (.inr (.inr ω)))))

theorem bad_image (r : Regime H P) (e : P ≃ₜ Space J) :
    e '' r.bad = (fun x : Domain (Inputs H J) => x.2 ∘ Sum.inl) '' {x | test r e x = 0} := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hd,β,v,hv,hn⟩ := r.bad_iff.mp hp
    obtain ⟨a,z,w,hw⟩ := (Test.system_data (r.tree hd) (β : ℝ) v).mpr ⟨hv,hn⟩
    let x : Domain (Inputs H J) := (β,Sum.elim (e p)
      (Sum.elim v (Sum.elim a (Sum.elim z w))))
    refine ⟨x,?_,rfl⟩
    change Test.system (r.raw (e.symm (e p))) β v a z w = 0
    rw [e.symm_apply_apply]
    exact hw
  · rintro ⟨x,hx,rfl⟩
    let p := e.symm (x.2 ∘ Sum.inl)
    have hp : p ∈ r.domain := Test.positive (q := rawInput r e x)
      (b := x.1) (v := fun i => x.2 (.inr (.inl i)))
      (a := fun i => x.2 (.inr (.inr (.inl i))))
      (z := fun i => x.2 (.inr (.inr (.inr (.inl i)))))
      (w := fun ω => x.2 (.inr (.inr (.inr (.inr ω))))) hx
    refine ⟨p,r.bad_iff.mpr ⟨hp,x.1,fun i => x.2 (.inr (.inl i)),?_⟩,e.apply_symm_apply _⟩
    exact (Test.system_data (r.tree hp) _ _).mp
      ⟨fun i => x.2 (.inr (.inr (.inl i))),
        fun i => x.2 (.inr (.inr (.inr (.inl i)))),
        fun ω => x.2 (.inr (.inr (.inr (.inr ω)))),hx⟩

theorem bad_test [Fintype J] {r : Regime H P} {e : P ≃ₜ Space J}
    (ht : Test.DataTerms (rawInput r e)) : IsTest (e '' r.bad) := by
  rw [bad_image]
  exact term_test (test_term ht) Sum.inl

abbrev JointIndex (H : MenuSupport S) := SimplexIndex (Menu H) ⊕ Incidence H

def jointArray (H : MenuSupport S) : ParameterCoordinates H ≃ₜ Space (JointIndex H) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm

theorem fixed_terms (m : PositiveSimplex (Menu H)) :
    Test.DataTerms (rawInput (fixedRegime m) (Homeomorph.refl (Incidence H → ℝ))) :=
  ⟨fun ω => .parameter (m.val ω), fun i => Term.coord (I := Inputs H (Incidence H)) (.inl i)⟩

theorem joint_terms (base : Menu H) :
    Test.DataTerms (rawInput (jointRegime base) (jointArray H)) := by
  refine ⟨fun ω => ?_,fun i => Term.coord (I := Inputs H (JointIndex H)) (.inl (.inr i))⟩
  change Term (fun x : Domain (Inputs H (JointIndex H)) =>
    restoreSimplexCoordinates base (fun j => x.2 (.inl (.inl j))) ω)
  by_cases h : ω = base
  · simp only [restoreSimplexCoordinates,dite_eq_left h]
    exact (Term.parameter 1).sub (Term.sum _ fun j _ => Term.coord (I := Inputs H (JointIndex H)) (.inl (.inl j)))
  · simp only [restoreSimplexCoordinates,dite_eq_right h]
    exact Term.coord _

end CQL.RegularParameters
