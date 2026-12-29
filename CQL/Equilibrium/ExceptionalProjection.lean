module

public import CQL.Equilibrium.ExceptionalCount
public import CQL.Equilibrium.FiberProjection

/-!
# An exact zero projection for the nonhyperbolic locus

The existential coordinate at none is the imaginary part of a candidate
root. This test permits zero and nonzero imaginary-axis roots and imposes
no simple-root restriction. Only the normalized Jacobian is needed since
the extra tangent roots of the joint dynamics are negative.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open RealExp Matrix Polynomial Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def unpack (x : Domain (Option S)) : Domain S := (x.1,fun i => x.2 (some i))

def axis (x : Domain (Option S)) : ℂ := ⟨0,x.2 none⟩

def pencil (x : Domain (Option S)) : Matrix S S ℂ :=
  scalar S (axis x) - (LinearMap.toMatrix'
    (normalizedJacobian T x.1 (unpack x).2)).map (algebraMap ℝ ℂ)

theorem determinant_pair : PairTerm (fun x => (pencil T x).det) := by
  apply PairTerm.det
  intro i j
  have he : PairTerm (fun x : Domain (Option S) => scalar S (axis x) i j) := by
    by_cases h : i = j
    · subst j
      simp only [scalar_apply,diagonal_apply_eq]
      exact ⟨.parameter 0,.coord none⟩
    · simp only [scalar_apply,diagonal_apply_ne _ h]
      exact .const _
  exact he.sub ((jacobian_term T i j).substitute unpack .base (fun k => .coord (some k))).toComplex

def exceptionalTest (x : Domain (Option S)) : ℝ :=
  residual T (unpack x) + ((pencil T x).det.re^2 + (pencil T x).det.im^2)

theorem exceptionalTest_term : Term (exceptionalTest T) := by
  have hd := determinant_pair T
  have hr := (residual_term T).substitute unpack .base (fun k => .coord (some k))
  unfold exceptionalTest
  simp only [sq]
  exact hr.add ((hd.1.mul hd.1).add (hd.2.mul hd.2))

theorem axis_root_iff (x : Domain (Option S)) :
    axis x ∈ complexCharacteristicRoots (normalizedJacobian T x.1 (unpack x).2) ↔
      (pencil T x).det = 0 := by
  rw [complexCharacteristicRoots,← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ S),
    LinearMap.toMatrix_eq_toMatrix',mem_aroots,and_iff_right (Matrix.charpoly_monic _).ne_zero,
    aeval_def,eval₂_eq_eval_map,← charpoly_map,eval_charpoly]
  rfl

theorem exceptionalTest_zero (x : Domain (Option S)) :
    exceptionalTest T x = 0 ↔ IsSVE T x.1 (unpack x).2 ∧
      axis x ∈ complexCharacteristicRoots (normalizedJacobian T x.1 (unpack x).2) := by
  rw [exceptionalTest,add_eq_zero_iff_of_nonneg (residual_nonneg T _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff,sq_eq_zero_iff,axis_root_iff]
  rw [Complex.ext_iff,Complex.zero_re,Complex.zero_im]
  exact and_congr_left' (residual_zero T x.1 (unpack x).2)

theorem exceptional_projection :
    exceptional T = zeroProjection (exceptionalTest T) := by
  ext b
  constructor
  · rintro ⟨β,rfl,v,hv,hbad⟩
    unfold HyperbolicSpectrum at hbad
    push Not at hbad
    obtain ⟨z,hz,hre⟩ := hbad
    let x : Domain (Option S) := (β,fun i => Option.elim i z.im v)
    have hax : axis x = z := Complex.ext hre.symm rfl
    refine ⟨β,rfl,x.2,(exceptionalTest_zero T x).mpr ⟨hv,?_⟩⟩
    rw [hax]
    exact hz
  · rintro ⟨β,rfl,u,h⟩
    obtain ⟨hv,hz⟩ := (exceptionalTest_zero T (β,u)).mp h
    exact ⟨β,rfl,_,hv,fun hh => hh _ hz rfl⟩

end CQL.ExpTangent
