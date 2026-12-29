module

public import CQL.Hopf.Coefficient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact relation to the printed X,Y coordinates in Appendix E.4 -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

def xy (p : Pair) : Pair := (p.1-1/2,(2*(p.2-1/2)-(p.1-1/2))/√3)

def xyVelocity (v : Pair) : Pair := (v.1,(2*v.2-v.1)/√3)

def xyDirection (n : Pair) : Pair := (n.1,n.2/√3)

theorem printed_unit {n : Pair} (hn : n ∈ unit) :
    (xyDirection n).1^2 + (xyDirection n).2^2 = 1 := by
  change n.1^2+(n.2/omega)^2 = 1
  rw [div_pow,omega_sq]
  exact hn

theorem printed_point (n : Pair) (u : ℝ) :
    xy (point 1 n u) = shape n u • xyDirection n := by
  apply Prod.ext <;> simp only [xy,point,toPlane,polar,mid,shape,xyDirection,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem printed_linear {β : Sensitivity} (hβ : (β:ℝ) = 8) (p : Pair) :
    xyVelocity (fderiv ℝ (planarDrift β) center (p-center)) =
      (-√3 * (xy p).2,√3 * (xy p).1) := by
  have hp := omega_pos
  have hs := omega_sq
  unfold omega at hp hs
  rw [(hasFDerivAt_planarDrift β).fderiv,planarJacobian_apply,hβ]
  apply Prod.ext <;> simp only [xy,xyVelocity,center,Prod.fst_sub,Prod.snd_sub] <;> field_simp
  · ring
  · linear_combination -4*(2*p.1-1)*hs

theorem shape_limit {ε : ℝ} (he : 0 < ε) : ∀ᶠ u in 𝓝[>] (0:ℝ),
    ∀ n ∈ unit, |shape n u / u - 1| < ε := by
  have hh : ∀ᶠ u in 𝓝 (0:ℝ), ∀ n ∈ unit, |radius u n 1 - 1| < ε := by
    apply compact_test compact_unit
    intro n _
    rw [← nhds_prod_eq]
    have hc : Continuous (fun p : Pair × ℝ => |radius p.2 p.1 1 - 1|) := by
      unfold radius a b
      fun_prop
    exact hc.continuousAt (gt_mem_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with u hu h n hn
  rw [shape_eq,mul_div_cancel_left₀ _ (show (0:ℝ) < u from hu).ne']
  exact h _ hn

/-- This angularly corrected radius agrees with the printed Euclidean
radius to first order. Its physical speed is u³ times the stated coefficient.
The motion formula is the derivative identity `point_deriv` at s = 1. -/
theorem printed_cubic {β : Sensitivity} (hβ : (β:ℝ) = 8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n ∈ unit, 0 < shape n u ∧ 0 < dr 1 n u ∧
      |shape n u / u - 1| < ε ∧ |radialCoefficient n u - (-(97/27))| < ε ∧
      ∃ c : ℝ, planarDrift β (point 1 n u) =
        motion 1 n u c (u^3 * radialCoefficient n u) := by
  filter_upwards [eventually_small,shape_limit he,critical_coefficient he] with u hu hl hc n hn
  obtain ⟨hp,hd⟩ := hu.at_one hn
  refine ⟨hp,hd,hl n hn,hc n hn,?_⟩
  rw [← planeField_eq,hβ,radialCoefficient,mul_div_cancel₀ _ (pow_ne_zero _ hu.1.ne')]
  exact ⟨_,physical_motion hn hu.1 hp hd 8⟩

end CQL.Cycling.Hopf
