module

public import CQL.Equilibrium.ScaledMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The positive-weight coordinates of an equilibrium

December 24, equations (B.1), (B.2) and (B.6), lines 2833–2840 and 2859–2860.
On the positive orthant the logarithmic presentation of G agrees with the
explicit rational menu formula. The chain rule recovers the unit response.
-/

@[expose] public section
noncomputable section
namespace CQL.ExceptionalArcs
open ExpTangent Matrix Set
variable {S : Type*}

def weights (u : Valuation S) : Valuation S := fun i => Real.exp (u i)

def share [DecidableEq S] (z : Valuation S) (ω : Finset S) (i : S) : ℝ :=
  if i ∈ ω then z i / ∑ j ∈ ω, z j else 0

theorem share_weights [DecidableEq S] (β : Sensitivity) (v : Valuation S)
    (ω : Finset S) (i : S) :
    share (weights (scaled β v)) ω i = logit β v ω i := rfl

variable [Fintype S] [DecidableEq S] (T : ReducedTree S)

def G (z : Valuation S) : Valuation S := assessment T 1 (fun i => Real.log (z i))

def frequency (z : Valuation S) (i : S) : ℝ :=
  ∑ ω ∈ menusFor T.support i, T.parameters.mass ω * share z ω.val i

theorem denominators {z : Valuation S} (hz : ∀ i, 0 < z i) :
    (∀ ω : Menu T.support, 0 < ∑ j ∈ ω.val, z j) ∧ ∀ i, 0 < frequency T z i := by
  have hm (ω : Menu T.support) : 0 < ∑ j ∈ ω.val, z j :=
    Finset.sum_pos (fun i _ => hz i) (T.support.menu_ne ω.val ω.property)
  refine ⟨hm,fun i => Finset.sum_pos (fun ω hω => mul_pos (T.parameters.mass_pos ω) ?_)
    (menusFor_nonempty T.support i)⟩
  rw [share,ite_eq_left (mem_menusFor.mp hω)]
  exact div_pos (hz i) (hm ω)

theorem rational_formula {z : Valuation S} (hz : ∀ i, 0 < z i) (i : S) :
    G T z i = (∑ ω ∈ menusFor T.support i,
      T.parameters.mass ω * share z ω.val i * payoff0 T ω.val i) / frequency T z i := by
  have he (ω : Finset S) :
      logit 1 (fun j => Real.log (z j)) ω i = share z ω i := by
    simp [logit,logitDenom,share,Real.exp_log (hz _)]
  simp only [G,assessment,rewardMass,profileRewardMass,propensity,selectionMass,
    logitProfile,he,frequency]

theorem G_mem {z : Valuation S} (hz : ∀ i, 0 < z i) (P : Subfield ℝ)
    (hp : parameters T 1 ⊆ P) (hP : ∀ i, z i ∈ P) (i : S) : G T z i ∈ P := by
  refine assessment_in_field T 1 _ P hp (fun j => ?_) i
  simp only [NNReal.coe_one,one_mul,Real.exp_log (hz j)]
  exact hP j

theorem G_weights (u : Valuation S) : G T (weights u) = assessment T 1 u := by
  simp [G,weights,Real.log_exp]

theorem equilibrium_weights {β : Sensitivity} {v : Valuation S} (hv : IsSVE T β v) :
    v = G T (weights (scaled β v)) ∧
      scaled β v = (β : ℝ) • G T (weights (scaled β v)) := by
  have h : v = G T (weights (scaled β v)) := by
    rw [G_weights]
    exact (show v = assessment T β v from hv).trans (recover_scaled T β v).symm
  exact ⟨h,congrArg (fun w : Valuation S => (β : ℝ) • w) h⟩

theorem G_differentiable {z : Valuation S} (hz : ∀ i, 0 < z i) :
    DifferentiableAt ℝ (G T) z := by
  have hlog : DifferentiableAt ℝ (fun x : Valuation S => fun i => Real.log (x i)) z :=
    differentiableAt_pi.mpr fun i => (differentiableAt_apply i z).log (hz i).ne'
  exact ((contDiff_assessment T 1).differentiable (by simp) _).comp z hlog

/-- The factor on the right scales the columns of the derivative of G. -/
def response (z : Valuation S) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (G T) z).toLinearMap * diagonal z

theorem response_weights (u : Valuation S) :
    response T (weights u) = unitResponse T u := by
  let L : Valuation S →L[ℝ] Valuation S :=
    ContinuousLinearMap.pi fun i => Real.exp (u i) • ContinuousLinearMap.proj i
  have he : HasFDerivAt weights L u :=
    hasFDerivAt_pi.mpr fun i => (hasFDerivAt_apply i u).exp
  have he' (j : S) : L (Pi.single j 1) = weights u j • (Pi.single j 1 : Valuation S) := by
    funext k
    by_cases h : k = j <;> simp [L,weights,h]
  have hc : G T ∘ weights = assessment T 1 := funext (G_weights T)
  have hg : DifferentiableAt ℝ (G T) (weights u) :=
    G_differentiable T fun _ => Real.exp_pos _
  ext i j
  rw [response,Matrix.mul_diagonal,unitResponse,← hc,fderiv_comp u hg he.differentiableAt,
    he.fderiv]
  change fderiv ℝ (G T) (weights u) (Pi.single j 1) i * weights u j =
    fderiv ℝ (G T) (weights u) (L (Pi.single j 1)) i
  rw [he',map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem response_in_field (u : Valuation S) (i j : S) :
    response T (weights u) i j ∈ coefficients T u := by
  rw [response_weights]
  exact response_mem T u i j

theorem jacobian (β : Sensitivity) (v : Valuation S) :
    LinearMap.toMatrix' (normalizedJacobian T β v) =
      (β : ℝ) • response T (weights (scaled β v)) - 1 := by
  rw [response_weights,scaled_matrix]

end CQL.ExceptionalArcs
