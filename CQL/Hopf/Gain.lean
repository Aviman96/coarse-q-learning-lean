module

public import CQL.Hopf.Tube
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angularly corrected radial drift is increasing in sensitivity

Use the physical radius parameter u. On the curve u = constant the
uncorrected radius is u + u² a(n) + u³ b(n). The radial test is the
instantaneous velocity relative to this curve, measured in the original
clock. Its β derivative divided by u extends continuously to 1/8.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

def shape (n : Pair) (u : ℝ) := radius 1 n u

def testLinear (n : Pair) (u : ℝ) (w : Pair) :=
  radial n w - tangent n w * (da u n 1 / radius u n 1)

def planeField (p : Pair) (b : ℝ) : Pair :=
  (sigmoid (b * -bValue p.1 p.2) - p.1,
    sigmoid (b * (cValue (3/2) p.2 - bValue p.1 p.2)) - p.2)

def test (n : Pair) (u b : ℝ) :=
  testLinear n u (fromVelocity 1 (planeField (point u n 1) b))

def args (n : Pair) (u : ℝ) : Pair :=
  let z := polar u n 1
  let d := gap z / (1-u*bLin z)
  (d,d+mid z/(1-u*cLin z))

def gainTerm (u b x : ℝ) := sigmoid (b*(u*x)) * (1-sigmoid (b*(u*x))) * x

def gain (n : Pair) (u b : ℝ) :=
  testLinear n u (fromVelocity 1
    (gainTerm u b (args n u).1,gainTerm u b (args n u).2))

theorem planeField_eq (p : Pair) (β : Sensitivity) :
    planeField p (β:ℝ) = planarDrift β p := (planarDrift_eq _ _).symm

theorem gaps_eq (u : ℝ) (n : Pair) (h : Regular u (polar u n 1)) :
    -bValue (point u n 1).1 (point u n 1).2 = u * (args n u).1 ∧
    cValue (3/2) (point u n 1).2 - bValue (point u n 1).1 (point u n 1).2 =
      u * (args n u).2 := by
  let z := polar u n 1
  have hb : -bValue (toPlane u z).1 (toPlane u z).2 = u * (gap z/(1-u*bLin z)) := by
    unfold bValue
    rw [show 2-(toPlane u z).1-(toPlane u z).2 = 1-u*bLin z by
      unfold toPlane bLin; dsimp; ring, ← mul_div_assoc, ← neg_div]
    congr 1
    dsimp [toPlane,gap,mid]
    ring
  have hc : cValue (3/2) (toPlane u z).2 = u * (mid z/(1-u*cLin z)) := by
    unfold cValue
    rw [show 1+(toPlane u z).2 = 3/2*(1-u*cLin z) by unfold toPlane cLin; dsimp; ring]
    dsimp [toPlane]
    have hn : 1-u*cLin z ≠ 0 := h.2
    field_simp
    ring
  refine ⟨hb,?_⟩
  change cValue _ (toPlane u z).2 - bValue (toPlane u z).1 (toPlane u z).2 =
    u * (gap z/(1-u*bLin z)+mid z/(1-u*cLin z))
  rw [sub_eq_add_neg,hb,hc,mul_add,add_comm]

theorem test_deriv {n : Pair} {u : ℝ} (h : Regular u (polar u n 1)) (b : ℝ) :
    HasDerivAt (test n u) (u*gain n u b) b := by
  have hl (x y : ℝ) : HasDerivAt (fun t => sigmoid (t*(u*x))-y) (u*gainTerm u b x) b := by
    refine (((hasDerivAt_sigmoid _).comp b ((hasDerivAt_id' b).mul_const (u*x))).sub_const y).congr_deriv ?_
    dsimp [gainTerm]
    ring
  have dx : HasDerivAt (fun t => (planeField (point u n 1) t).1)
      (u * gainTerm u b (args n u).1) b := by
    simp only [planeField,(gaps_eq u n h).1]
    exact hl _ _
  have dy : HasDerivAt (fun t => (planeField (point u n 1) t).2)
      (u * gainTerm u b (args n u).2) b := by
    simp only [planeField,(gaps_eq u n h).2]
    exact hl _ _
  have X := dx.div_const 1
  have Y := ((dy.const_mul 2).sub dx).div_const 1
  refine (((X.const_mul n.1).add ((Y.const_mul n.2).div_const 3)).sub
    ((((Y.const_mul n.1).sub (X.const_mul n.2)).div_const 3).mul_const
      (da u n 1 / radius u n 1))).congr_deriv ?_
  simp only [gain,testLinear,radial,tangent,fromVelocity]
  ring

theorem gain_zero {n : Pair} (hn : n ∈ unit) (b : ℝ) : gain n 0 b = 1/8 := by
  change n.1^2+n.2^2/3 = 1 at hn
  simp [gain,gainTerm,args,testLinear,fromVelocity,radial,da,polar,gap,mid]
  linear_combination 1/8 * hn

theorem gain_cont (n : Pair) (b : ℝ) :
    ContinuousAt (fun p : Pair × ℝ × ℝ => gain p.1 p.2.1 p.2.2) (n,0,b) := by
  have hp : Continuous (fun p : Pair × ℝ × ℝ => polar p.2.1 p.1 1) :=
    polar_smooth.continuous.comp (f := fun p : Pair × ℝ × ℝ => ((p.1,1),p.2.1)) (by fun_prop)
  have hc : ContinuousAt (fun p : Pair × ℝ × ℝ => args p.1 p.2.1) (n,0,b) := by
    unfold args gap bLin cLin mid
    fun_prop (disch := simp)
  have hr : Continuous (fun p : Pair × ℝ × ℝ => radius p.2.1 p.1 1) :=
    R_smooth.continuous.comp (f := fun p : Pair × ℝ × ℝ => ((p.1,1),p.2.1)) (by fun_prop)
  have hd : Continuous (fun p : Pair × ℝ × ℝ => da p.2.1 p.1 1) := by
    unfold da db energy u w v radial tangent quad cube a
    fun_prop
  unfold gain testLinear radial tangent fromVelocity gainTerm
  fun_prop (disch := simp)

end CQL.Cycling.Hopf
