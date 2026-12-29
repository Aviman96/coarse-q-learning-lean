module

public import CQL.Hopf.Expansion
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The exact scaled centered planar field of December E.1(iv) -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set
open scoped Topology

abbrev Pair := ℝ × ℝ

def k : ℝ := 97/27
theorem k_pos : 0 < k := by norm_num [k]

def beta (s : ℝ) : Sensitivity := ⟨8 + 8*k*s^2, by have := k_pos; positivity⟩

def spin (z : Pair) : Pair := (-z.2, 3*z.1)
def mid (z : Pair) := (z.1+z.2)/2
def gap (z : Pair) := (z.1-z.2)/2
def bLin (z : Pair) := z.1 + mid z
def cLin (z : Pair) := -2 * mid z/3

def toPlane (s : ℝ) (z : Pair) : Pair := (1/2+s*z.1, 1/2+s*mid z)
def toVelocity (s : ℝ) (v : Pair) : Pair := (s*v.1,s*mid v)

def quad (z : Pair) : Pair :=
  (3*z.1^2/2-z.1*z.2-z.2^2/2, 5*z.1^2/6-7*z.1*z.2/3-7*z.2^2/6)

def cube (z : Pair) : Pair :=
  (11*z.1^3/12 + 13*z.1^2*z.2/4 - 21*z.1*z.2^2/4 + 13*z.2^3/12,
    -631*z.1^3/36 - 49*z.1^2*z.2/12 + 41*z.1*z.2^2/12 - 49*z.2^3/36)

def tail (s a b : ℝ) := a*b^2 / (1-s*b)
def logTerm (s u v w : ℝ) :=
  let z := u+s*v+s^2*w
  let d := (8+8*k*s^2)*z
  2*w + 2*k*z + d^3*remSig (s*d)

def tailQ (s : ℝ) (z : Pair) :=
  logTerm s (gap z) (gap z*bLin z) (tail s (gap z) (bLin z))
def tailR (s : ℝ) (z : Pair) :=
  logTerm s z.1 (gap z*bLin z+mid z*cLin z)
    (tail s (gap z) (bLin z) + tail s (mid z) (cLin z))

def cubic (s : ℝ) (z : Pair) : Pair := (tailQ s z, 2*tailR s z - tailQ s z)
def scaled (s : ℝ) (z : Pair) : Pair := spin z + s • quad z + s^2 • cubic s z

theorem cubic_zero (z : Pair) :
    cubic 0 z = cube z + k • (z + spin z) := by
  apply Prod.ext <;>
    simp [cubic, cube, spin, gap, bLin, cLin, mid, tailQ, tailR, logTerm, tail] <;> ring

def Regular (s : ℝ) (z : Pair) : Prop := 1-s*bLin z ≠ 0 ∧ 1-s*cLin z ≠ 0

@[fun_prop] theorem logTerm_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {s u v w : E → ℝ} (hs : ContDiffAt ℝ 1 s p)
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) (hw : ContDiffAt ℝ 1 w p) :
    ContDiffAt ℝ 1 (fun t => logTerm (s t) (u t) (v t) (w t)) p := by
  have hh := remSig_smooth
  unfold logTerm
  fun_prop

theorem cubic_smooth (s : ℝ) (z : Pair) (h : Regular s z) :
    ContDiffAt ℝ 1 (fun p : Pair × ℝ => cubic p.2 p.1) (z,s) := by
  unfold cubic tailQ tailR tail
  have h₁ : ContDiff ℝ 1 bLin := by unfold bLin mid; fun_prop
  have h₂ : ContDiff ℝ 1 cLin := by unfold cLin mid; fun_prop
  have h₃ : ContDiff ℝ 1 mid := by unfold mid; fun_prop
  have h₄ : ContDiff ℝ 1 gap := by unfold gap; fun_prop
  fun_prop (disch := first | exact h.1 | exact h.2)

private theorem div_decomp (s u v : ℝ) (h : 1-s*v ≠ 0) :
    u/(1-s*v) = u+s*(u*v)+s^2*tail s u v := by
  unfold tail
  field_simp
  ring

private theorem log_decomp (s u v w : ℝ) :
    Real.sigmoid ((beta s:ℝ)*(s*(u+s*v+s^2*w))) =
      1/2+s*(2*u+s*(2*v)+s^2*logTerm s u v w) := by
  rw [sigmoid_decomp]
  change 1/2+(8+8*k*s^2)*(s*_)/4+((8+8*k*s^2)*(s*_))^3*remSig ((8+8*k*s^2)*(s*_)) = _
  rw [← mul_assoc, mul_comm (8+8*k*s^2) s, mul_assoc]
  unfold logTerm
  ring

theorem scaled_eq (s : ℝ) (z : Pair) (h : Regular s z) :
    planarDrift (beta s) (toPlane s z) = toVelocity s (scaled s z) := by
  have hb : -bValue (toPlane s z).1 (toPlane s z).2 = s * (gap z/(1-s*bLin z)) := by
    unfold bValue
    rw [show 2-(toPlane s z).1-(toPlane s z).2 = 1-s*bLin z by
      unfold toPlane bLin; dsimp; ring, ← mul_div_assoc, ← neg_div]
    congr 1
    dsimp [toPlane,gap,mid]
    ring
  have hc : cValue (3/2) (toPlane s z).2 = s * (mid z/(1-s*cLin z)) := by
    unfold cValue
    rw [show 1+(toPlane s z).2 = 3/2*(1-s*cLin z) by unfold toPlane cLin; dsimp; ring]
    dsimp [toPlane]
    field_simp [h.2]
    ring
  have hr : cValue (3/2) (toPlane s z).2 - bValue (toPlane s z).1 (toPlane s z).2 =
      s*(z.1+s*(gap z*bLin z+mid z*cLin z)+
        s^2*(tail s (gap z) (bLin z)+tail s (mid z) (cLin z))) := by
    rw [sub_eq_add_neg, hb, hc, div_decomp _ _ _ h.1, div_decomp _ _ _ h.2]
    unfold gap mid
    ring
  rw [planarDrift_eq, hr, hb, div_decomp _ _ _ h.1, log_decomp, log_decomp]
  apply Prod.ext <;>
    simp only [toPlane,toVelocity,scaled,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul, spin,quad,cubic,tailR,tailQ,cLin,bLin,gap,mid] <;> ring

end CQL.Cycling.Hopf
