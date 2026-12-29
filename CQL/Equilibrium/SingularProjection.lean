module

public import CQL.Equilibrium.ExpTerms
public import CQL.Equilibrium.RegularFibers

/-!
# A single exponential equation for the singular equilibrium locus

The determinant and the residuals use the actual normalized Jacobian
and conditionally weighted assessment. The coefficients, finite support
and menu incidences stay fixed as the sensitivity and valuation vary.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open RealExp Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

omit [Fintype S] in
private theorem prob_term (ω : Finset S) (i : S) :
    Term (fun x : Domain S => logit x.1 x.2 ω i) := by
  by_cases hi : i ∈ ω
  · simp only [logit_of_mem _ _ hi,logitDenom]
    exact (Term.base.mul (.coord i)).exp.div
      (Term.sum _ fun j _ => (Term.base.mul (.coord j)).exp)
  · simp only [logit_of_notMem _ _ hi]
    exact .parameter _

theorem propensity_term (i : S) :
    Term (fun x : Domain S => propensity T x.1 x.2 i) := by
  simp only [propensity,selectionMass,logitProfile]
  exact Term.sum _ fun ω _ => (Term.parameter _).mul (prob_term ω.val i)

theorem assessment_term (i : S) :
    Term (fun x : Domain S => assessment T x.1 x.2 i) := by
  unfold assessment
  refine Term.div ?_ (propensity_term T i)
  simp only [rewardMass,profileRewardMass,logitProfile]
  exact Term.sum _ fun ω _ =>
    ((Term.parameter _).mul (prob_term ω.val i)).mul (.parameter _)

theorem determinant_term :
    Term (fun x : Domain S => LinearMap.det (normalizedJacobian T x.1 x.2)) := by
  simp_rw [← LinearMap.det_toMatrix']
  apply Term.det
  intro i j
  change Term (fun x : Domain S =>
    fderiv ℝ (assessment T x.1) x.2 (Pi.single j 1) i - (Pi.single j 1 : Valuation S) i)
  simp_rw [assessment_partial_eq_sum]
  refine Term.sub ((Term.base.div (propensity_term T i)).mul ?_) (.parameter _)
  exact Term.sum _ fun ω _ =>
    (((Term.parameter _).mul (prob_term ω.val i)).mul (prob_term ω.val j)).mul
      ((assessment_term T i).sub (.parameter _))

def singularTest (x : Domain S) : ℝ :=
  (∑ i, (x.2 i - assessment T x.1 x.2 i)^2) +
    (LinearMap.det (normalizedJacobian T x.1 x.2))^2

theorem singularTest_term : Term (singularTest T) := by
  unfold singularTest
  simp only [sq]
  exact Term.add (Term.sum _ fun i _ =>
    ((Term.coord i).sub (assessment_term T i)).mul ((Term.coord i).sub (assessment_term T i)))
    ((determinant_term T).mul (determinant_term T))

theorem singularTest_zero (β : Sensitivity) (v : Valuation S) :
    singularTest T (β,v) = 0 ↔ IsSVE T β v ∧ ¬ RegularAt T β v := by
  unfold singularTest
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [IsSVE,RegularAt,sub_eq_zero,funext_iff]

/-- Every singular sensitivity, without an a priori bound on the half-line. -/
def singularLevels : Set ℝ := {b | ∃ t : Sensitivity, (t : ℝ) = b ∧ ¬ Regular T t}

theorem mem_singularLevels {t : Sensitivity} :
    (t : ℝ) ∈ singularLevels T ↔ ¬ Regular T t := by
  constructor
  · rintro ⟨s,h,hs⟩
    exact (show s = t from Subtype.ext h) ▸ hs
  · exact fun h => ⟨t,rfl,h⟩

theorem singularLevels_eq_projection : singularLevels T = zeroProjection (singularTest T) := by
  ext b
  simp only [singularLevels,zeroProjection,mem_ofPred_eq,singularTest_zero,Regular,
    not_forall,exists_prop]

theorem singularLevels_pos : singularLevels T ⊆ Ioi 0 := by
  rintro _ ⟨t,rfl,ht⟩
  suffices t ≠ 0 from (show (0 : Sensitivity) < t from lt_of_le_of_ne bot_le this.symm)
  rintro rfl
  exact ht (regular_zero T)

theorem singularLevels_no_interval (h : RationalRegular T) {a b : ℝ} (hab : a < b) :
    ¬ Ioo a b ⊆ singularLevels T := by
  intro hs
  obtain ⟨q,hq⟩ := exists_rat_btwn hab
  have hm := hs (show (q : ℝ) ∈ Ioo a b from hq)
  have he : (rationalSensitivity q : ℝ) = (q : ℝ) :=
    max_eq_left (le_of_lt (singularLevels_pos T hm))
  exact (mem_singularLevels T).mp (he.symm ▸ hm) (h q)

end CQL.Regularity
