module

public import CQL.Welfare.RobustCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cost of reaching the avoidance benchmark

The drift calculation holds at every interior record reaching the
benchmark, independently of whether that point lies on a periodic orbit.
-/

@[expose] public section
noncomputable section

open Set
namespace CQL.Cycling.Robust.Record

variable {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ}

def score (θ : Θ) (x : ℝ × ℝ) : ℝ := θ.avoid + θ.d * x.1 - θ.e * x.2

def drift (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) : ℝ :=
  θ.H (shares β (θ.values p)) - θ.H p

theorem derivative {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (θ.field β (γ t)) t) :
    HasDerivAt (θ.H ∘ γ) (drift θ β (γ t)) t := by
  have hx : HasDerivAt (fun s => (γ s).1) (θ.field β (γ t)).1 t :=
    by have h₀ := hasFDerivAt_fst.comp_hasDerivAt t h; exact h₀
  have hy : HasDerivAt (fun s => (γ s).2) (θ.field β (γ t)).2 t :=
    by have h₀ := hasFDerivAt_snd.comp_hasDerivAt t h; exact h₀
  have he : θ.H ∘ γ = fun s =>
      (θ.avoid + θ.a * θ.d - θ.b * θ.e) + (-(θ.a * θ.d)) * (γ s).1 + θ.b * θ.e * (γ s).2 :=
    funext fun s => θ.H_affine (γ s)
  rw [he]
  apply (((hx.const_mul (-(θ.a * θ.d))).const_add _).add (hy.const_mul (θ.b * θ.e))).congr_deriv
  rw [drift,θ.H_affine,θ.H_affine]
  simp only [Θ.field,Prod.fst_sub,Prod.snd_sub]
  ring

theorem negative_drift (hg : θ.Good) (hb : 0 < β) (hx : p ∈ Square) (hw : θ.avoid ≤ θ.H p) :
    drift θ β p < θ.a * θ.d - θ.b * θ.e / 2 ∧ θ.a * θ.d - θ.b * θ.e / 2 < 0 := by
  have hm := θ.current_B_majority hg hb hx hw
  have ha := mul_pos (mul_pos θ.a_pos (sub_pos.mpr hg.1)) (shares_mem β (θ.values p)).1.1
  have he : 0 < θ.b * θ.e := mul_pos θ.b_pos (sub_pos.mpr hg.2.1)
  have hh : 0 < θ.a * θ.d * (shares β (θ.values p)).1 := ha
  refine ⟨?_, sub_neg.mpr hg.2.2.2.2.2⟩
  rw [drift, Θ.H, Θ.X, Θ.Y]
  linarith only [mul_lt_mul_of_pos_left hm he,hh,hw]

theorem central_increment (p : ℝ × ℝ) :
    plus.H p - plus.avoid = 99/100 * plus.X p.1 - 5/2 * plus.Y p.2 := by
  have hd : plus.d = 99/100 := by
    norm_num [Θ.d,Θ.v,Θ.u,plus,rowAB]
  have he : plus.e = 5/2 := by
    norm_num [Θ.e,Θ.z,Θ.w,plus,rowBC,show bc ≠ ab by decide]
  rw [Θ.H,hd,he]
  ring

theorem break_even (hb : 0 < β) (hx : p ∈ Square) (hw : plus.avoid ≤ plus.H p) :
    0 < plus.Y p.2 ∧ 5/2 < plus.X p.1 / plus.Y p.2 ∧
    3/7 < plus.B p.1 p.2 ∧ 151/349 ≤ plus.B p.1 p.2 ∧
    plus.C p.2 ≤ 3/8 ∧ 1/2 < 1 - (shares β (plus.values p)).2 ∧
    drift plus β p < 33/100 - 5/12 ∧ 33/100 - 5/12 < (0:ℝ) := by
  have hy := plus.Y_pos hx.2.2
  obtain ⟨he,hc,_,ha,hb',_⟩ := Θ.plus_checks
  have hd := negative_drift Θ.good_plus hb hx hw
  rw [ha,hb'] at hd
  have hB := he.ge.trans (plus.B_lower Θ.good_plus hx hw)
  refine ⟨hy,?_,lt_of_lt_of_le (by norm_num) hB,hB,
    (plus.C_le Θ.good_plus.2.2.2.1 hx.2).trans_eq hc,
    plus.current_B_majority Θ.good_plus hb hx hw,hd⟩
  rw [lt_div_iff₀ hy]
  linarith only [central_increment p,hw,hy]

end CQL.Cycling.Robust.Record
