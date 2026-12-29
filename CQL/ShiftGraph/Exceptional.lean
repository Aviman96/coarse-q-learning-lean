module

public import CQL.ShiftGraph.CriticalPair
public import CQL.ShiftGraph.Witness

/-!
# Bad fold and coincidence witnesses

The two points share the same real height by construction. The
disjunction includes singularities at which the full Jacobian of
the augmented system is singular. No connectedness is needed for
encoding the bad set itself.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

def Broken (g : Assessment S) (x y : Plane S) : Prop :=
  g x = 0 ∧ stateDet g x = 0 ∧
    (foldJacobian g x = 0 ∨ (g y = 0 ∧ stateDet g y = 0 ∧ x.1 ≠ y.1))

def Valid (T : ReducedTree S) : Prop := Good (equation T) ∧ Separated (equation T)

abbrev Axis (S : Type*) := Option (S ⊕ S)

def point (j : S → S ⊕ S) (x : Domain (Axis S)) : Plane S :=
  (fun i => x.2 (some (j i)),x.2 none)

theorem broken_iff (T : ReducedTree S) :
    ¬ Valid T ↔ ∃ z : Axis S → ℝ,
      Broken (equation T) (point Sum.inl (0,z)) (point Sum.inr (0,z)) := by
  constructor
  · intro hn
    by_cases h : Good (equation T)
    · have h' : ¬ Separated (equation T) := fun hp => hn ⟨h,hp⟩
      unfold Separated at h'
      push Not at h'
      obtain ⟨⟨u,b⟩,⟨w,c⟩,hu,hd,hw,he,hbc,hnw⟩ := h'
      change b = c at hbc
      subst c
      refine ⟨fun i => Option.elim i b (Sum.elim u w),hu,hd,Or.inr ⟨hw,he,?_⟩⟩
      exact fun heq => hnw (Prod.ext heq rfl)
    · unfold Good at h
      push Not at h
      obtain ⟨⟨u,b⟩,hu,hd,he⟩ := h
      exact ⟨fun i => Option.elim i b (Sum.elim u u),hu,hd,Or.inl he⟩
  · rintro ⟨z,hu,hd,h⟩ ⟨hg,hs⟩
    rcases h with he | ⟨hw,he,hnw⟩
    · exact hg _ hu hd he
    · exact hnw (congrArg Prod.fst (hs _ _ hu hd hw he rfl))

theorem point_term (j : S → S ⊕ S) (L : Plane S →L[ℝ] ℝ) :
    Term (fun x => L (point j x)) := by
  let A := L.comp (ContinuousLinearMap.inl ℝ (Valuation S) ℝ)
  have he (x : Domain (Axis S)) :
      L (point j x) = (∑ i, x.2 (some (j i)) * A (Pi.single i 1)) + x.2 none * L (0,1) := by
    calc
      _ = L (((point j x).1,0) + x.2 none • ((0,1) : Plane S)) := by
        simp [point]
      _ = A (point j x).1 + x.2 none * L (0,1) := by rw [map_add,map_smul]; rfl
      _ = _ := by rw [observe_sum A (point j x).1]; rfl
  simp_rw [he]
  refine Term.add (Term.sum _ ?_) ((Term.coord none).mul (Term.parameter _))
  exact fun i _ => (Term.coord _).mul (Term.parameter _)

theorem broken_equation :
    Equation (fun x => Broken (equation (along m π d x.1))
      (point Sum.inl x) (point Sum.inr x)) := by
  have residual (j : S → S ⊕ S) :
      Equation (fun x => equation (along m π d x.1) (point j x) = 0) :=
    Equation.pi (fun i => (equation_form m π d i).term (point j) (point_term j))
      (fun _ => Term.parameter 0)
  have det (j : S → S ⊕ S) :
      Equation (fun x => stateDet (equation (along m π d x.1)) (point j x) = 0) :=
    Equation.zero ((state_form_det m π d).term (point j) (point_term j))
  have same : Equation (fun x : Domain (Axis S) =>
      (point Sum.inl x).1 = (point Sum.inr x).1) :=
    Equation.pi (fun i => Term.coord (some (Sum.inl i)))
      (fun i => Term.coord (some (Sum.inr i)))
  exact (residual Sum.inl).and ((det Sum.inl).and
    ((Equation.zero ((augmented_form m π d).term (point Sum.inl) (point_term Sum.inl))).or
      ((residual Sum.inr).and ((det Sum.inr).and same.not))))

end CQL.ShiftGraph
