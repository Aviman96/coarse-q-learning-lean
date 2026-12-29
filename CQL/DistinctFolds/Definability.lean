module

public import CQL.DistinctFolds.Sections
public import CQL.Equilibrium.SingularProjection

/-!
# Definability of the coincidence locus by projection

December 24, lines 3107–3108. We give one real exponential equation
in the parameters, sensitivity and two valuations. The totalized
field quotient of squared distance by itself tests distinctness.
No simplicity or connectedness hypothesis is needed. The free
probability variables omit any one supported menu in the joint chart.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Critical Regularity RealExp
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {I : Type*}

namespace Formula

def mass (a : Raw H) (β : Sensitivity) (v : Valuation S) (i : S) :=
  ∑ ω ∈ menusFor H i, a.1 ω * logit β v ω.val i

def mean (a : Raw H) (β : Sensitivity) (v : Valuation S) (i : S) :=
  (∑ ω ∈ menusFor H i, a.1 ω * logit β v ω.val i *
    extendIncidences H a.2 ω.val i) / mass a β v i

def matrix (a : Raw H) (β : Sensitivity) (v : Valuation S) : Matrix S S ℝ :=
  Matrix.of fun i j =>
    ((β:ℝ) / mass a β v i * ∑ ω ∈ menusFor H i,
      a.1 ω * logit β v ω.val i * logit β v ω.val j *
        (mean a β v i - extendIncidences H a.2 ω.val i)) - (Pi.single j 1 : Valuation S) i

def test (a : Raw H) (β : Sensitivity) (v : Valuation S) :=
  (∑ i, (v i - mean a β v i)^2) + (matrix a β v).det ^ 2

def diff (v w : Valuation S) := ∑ i, (v i - w i)^2

def pair (a : Raw H) (β : Sensitivity) (v w : Valuation S) :=
  test a β v + test a β w + (1 - diff v w / diff v w)^2

theorem test_actual (p : Parameters H) (β : Sensitivity) (v : Valuation S) :
    test (data p) β v = singularTest ⟨H,p⟩ (β,v) := by
  have he : matrix (data p) β v = LinearMap.toMatrix' (normalizedJacobian ⟨H,p⟩ β v) := by
    apply Matrix.ext
    intro i j
    change _ = fderiv ℝ (assessment ⟨H,p⟩ β) v (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i
    rw [assessment_partial_eq_sum]
    rfl
  rw [test,he,LinearMap.det_toMatrix']
  rfl

theorem test_nonneg (a : Raw H) (β : Sensitivity) (v : Valuation S) : 0 ≤ test a β v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

omit [DecidableEq S] in
theorem diff_zero (v w : Valuation S) : diff v w = 0 ↔ v = w := by
  rw [diff,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero,funext_iff]

theorem pair_zero (p : Parameters H) (β : Sensitivity) (v w : Valuation S) :
    pair (data p) β v w = 0 ↔
      (IsSVE ⟨H,p⟩ β v ∧ ¬ RegularAt ⟨H,p⟩ β v) ∧
      (IsSVE ⟨H,p⟩ β w ∧ ¬ RegularAt ⟨H,p⟩ β w) ∧ v ≠ w := by
  rw [pair,add_eq_zero_iff_of_nonneg
    (add_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _)) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _),
    test_actual,test_actual,singularTest_zero,singularTest_zero,and_assoc]
  by_cases he : diff v w = 0
  · simp [(diff_zero v w).mp he,diff]
  simp [div_self he,mt (diff_zero v w).mpr he]

variable {r : Domain I → Raw H} {v w : Domain I → Valuation S}

omit [Fintype S] in
private theorem logit_term (hv : ∀ i, Term (fun x => v x i)) (ω : Finset S) (i : S) :
    Term (fun x => logit x.1 (v x) ω i) := by
  by_cases hi : i ∈ ω
  · simp only [logit_of_mem _ _ hi,logitDenom]
    exact (Term.base.mul (hv i)).exp.div
      (Term.sum _ fun j _ => (Term.base.mul (hv j)).exp)
  simp only [logit_of_notMem _ _ hi]
  exact Term.parameter _

theorem test_term (hm : ∀ ω, Term (fun x => (r x).1 ω))
    (hp : ∀ e, Term (fun x => (r x).2 e)) (hv : ∀ i, Term (fun x => v x i)) :
    Term (fun x => test (r x) x.1 (v x)) := by
  have hy (i) : Term (fun x => mass (r x) x.1 (v x) i) :=
    Term.sum _ fun ω _ => (hm ω).mul (logit_term hv ω.val i)
  have he (i) (ω : Menu H) (hi : ω ∈ menusFor H i) :
      Term (fun x => extendIncidences H (r x).2 ω.val i) := by
    simp only [extendIncidences_apply H _ ω.property (mem_menusFor.mp hi)]
    exact hp _
  have hg (i) : Term (fun x => mean (r x) x.1 (v x) i) :=
    (Term.sum _ fun ω hi => ((hm ω).mul (logit_term hv ω.val i)).mul (he i ω hi)).div (hy i)
  have hd : Term (fun x => (matrix (r x) x.1 (v x)).det) := by
    apply Term.det
    intro i j
    simp only [matrix,Matrix.of_apply]
    refine Term.sub ((Term.base.div (hy i)).mul ?_) (.parameter _)
    exact Term.sum _ fun ω hω =>
      (((hm ω).mul (logit_term hv ω.val i)).mul (logit_term hv ω.val j)).mul
        ((hg i).sub (he i ω hω))
  simp only [test,sq]
  exact Term.add (Term.sum _ fun i _ =>
    ((hv i).sub (hg i)).mul ((hv i).sub (hg i))) (hd.mul hd)

theorem pair_term (hm : ∀ ω, Term (fun x => (r x).1 ω))
    (hp : ∀ e, Term (fun x => (r x).2 e)) (hv : ∀ i, Term (fun x => v x i))
    (hw : ∀ i, Term (fun x => w x i)) :
    Term (fun x => pair (r x) x.1 (v x) (w x)) := by
  have hd : Term (fun x => diff (v x) (w x)) := by
    simp only [diff,sq]
    exact Term.sum _ fun i _ => ((hv i).sub (hw i)).mul ((hv i).sub (hw i))
  have hs := (Term.parameter 1).sub (hd.div hd)
  simp only [pair,sq]
  exact ((test_term hm hp hv).add (test_term hm hp hw)).add (hs.mul hs)

/-- For fixed masses only the incidences and the two states vary
besides the shared nonnegative sensitivity. -/
theorem fixed_term (m : PositiveSimplex (Menu H)) :
    Term (fun x : Domain (Incidence H ⊕ S ⊕ S) =>
      pair (H := H) (m.val,fun e => x.2 (Sum.inl e)) x.1
        (fun i => x.2 (Sum.inr (Sum.inl i))) (fun i => x.2 (Sum.inr (Sum.inr i)))) :=
  pair_term (H := H) (I := Incidence H ⊕ S ⊕ S)
    (r := fun x => (m.val,fun e => x.2 (Sum.inl e)))
    (v := fun x i => x.2 (Sum.inr (Sum.inl i))) (w := fun x i => x.2 (Sum.inr (Sum.inr i)))
    (fun ω => .parameter (m.val ω)) (fun e => .coord (Sum.inl e))
    (fun i => .coord (Sum.inr (Sum.inl i))) (fun i => .coord (Sum.inr (Sum.inr i)))

theorem joint_term (base : Menu H) :
    Term (fun x : Domain (SimplexIndex (Menu H) ⊕ Incidence H ⊕ S ⊕ S) =>
      pair ((jointCoordinates base).read (fun i => x.2 (Sum.inl i),fun e => x.2 (Sum.inr (Sum.inl e))))
        x.1 (fun i => x.2 (Sum.inr (Sum.inr (Sum.inl i)))) (fun i => x.2 (Sum.inr (Sum.inr (Sum.inr i))))) := by
  refine pair_term (H := H) (I := SimplexIndex (Menu H) ⊕ Incidence H ⊕ S ⊕ S)
    (r := fun x => (jointCoordinates base).read
      (fun i => x.2 (Sum.inl i),fun e => x.2 (Sum.inr (Sum.inl e))))
    (v := fun x i => x.2 (Sum.inr (Sum.inr (Sum.inl i)))) (w := fun x i => x.2 (Sum.inr (Sum.inr (Sum.inr i))))
    ?_ (fun e => .coord (Sum.inr (Sum.inl e))) (fun i => .coord (Sum.inr (Sum.inr (Sum.inl i))))
    (fun i => .coord (Sum.inr (Sum.inr (Sum.inr i))))
  intro ω
  by_cases h : ω = base
  · simp only [jointCoordinates,restoreSimplexCoordinates,dite_eq_left h]
    exact (Term.parameter 1).sub (Term.sum _ fun i _ => .coord (Sum.inl i))
  simp only [jointCoordinates,restoreSimplexCoordinates,dite_eq_right h]
  exact .coord (Sum.inl ((otherIndexEquiv base).symm ⟨ω,h⟩))

theorem projection (p : Parameters H) :
    ¬ DistinctLevels ⟨H,p⟩ ↔ ∃ β v w, pair (data p) β v w = 0 := by
  simp only [DistinctLevels,not_forall,exists_prop,pair_zero,and_assoc]

theorem joint_projection (base : Menu H) (p : Parameters H) :
    ¬ DistinctLevels ⟨H,p⟩ ↔
      ∃ β v w, pair ((jointCoordinates base).read (parameterCoordinates base p)) β v w = 0 := by
  rw [read_joint,projection]

end Formula
end CQL.DistinctFolds
