module

public import CQL.Hopf.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The angular annulus contains a physical neighborhood of its interior -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

def fromVelocity (s : ℝ) (p : Pair) : Pair := (p.1/s,(2*p.2-p.1)/s)

def raw (s : ℝ) (p : Pair) : Pair := fromVelocity s (p-center)

def magnitude (s : ℝ) (p : Pair) := √(energy (raw s p))

def normal (s : ℝ) (p : Pair) := (magnitude s p)⁻¹ • raw s p

def tube (s : ℝ) := {p : Pair | ∃ n ∈ unit, ∃ r ∈ band, p = point s n r}

theorem continuous_radius (s r : ℝ) : Continuous (fun n => radius s n r) := by
  unfold radius a b
  fun_prop

theorem continuous_raw (s : ℝ) : Continuous (raw s) := by
  unfold raw fromVelocity
  fun_prop

theorem continuous_magnitude (s : ℝ) : Continuous (magnitude s) := by
  have := continuous_raw s
  unfold magnitude energy
  fun_prop

theorem energy_smul (c : ℝ) (n : Pair) : energy (c • n) = c^2*energy n := by
  simp only [energy,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem normal_unit {s : ℝ} {p : Pair} (hp : 0 < magnitude s p) : normal s p ∈ unit := by
  have hn : 0 ≤ energy (raw s p) := by unfold energy; positivity
  change energy ((magnitude s p)⁻¹ • raw s p) = 1
  rw [energy_smul,inv_pow,← show magnitude s p ^ 2 = energy (raw s p) from Real.sq_sqrt hn]
  exact inv_mul_cancel₀ (pow_ne_zero _ hp.ne')

theorem toVelocity_fromVelocity {s : ℝ} (hs : 0 < s) (p : Pair) :
    toVelocity s (fromVelocity s p) = p := by
  apply Prod.ext <;> dsimp [toVelocity,fromVelocity,mid] <;> field_simp
  ring

namespace Small

variable {s : ℝ} (h : Small s)
include h

theorem raw_plane (z : Pair) : raw s (toPlane s z) = z := by
  have hs := h.1
  apply Prod.ext <;> dsimp [raw,fromVelocity,toPlane,center,mid] <;> field_simp <;> ring

theorem plane_raw (p : Pair) : toPlane s (raw s p) = p := by
  have hs := h.1
  apply Prod.ext <;> dsimp [raw,fromVelocity,toPlane,center,mid] <;> field_simp <;> ring

theorem magnitude_point {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    magnitude s (point s n r) = radius s n r := by
  rw [magnitude,point,h.raw_plane,polar,energy_smul,show energy n = 1 from hn,mul_one]
  exact Real.sqrt_sq (h.frame hn hr).positive.le

theorem normal_point {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    normal s (point s n r) = n := by
  rw [normal,h.magnitude_point hn hr,point,h.raw_plane,polar,
    inv_smul_smul₀ (show radius s n r ≠ 0 from (h.frame hn hr).positive.ne')]

theorem tube_mem {p : Pair} (hp : 0 < magnitude s p)
    (hl : radius s (normal s p) lower ≤ magnitude s p)
    (hu : magnitude s p ≤ radius s (normal s p) upper) : p ∈ tube s := by
  have hc : Continuous (radius s (normal s p)) :=
    continuous_iff_continuousAt.mpr fun x => (radius_partial s _ x).continuousAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc lower_lt_upper.le hc.continuousOn ⟨hl,hu⟩
  refine ⟨_,normal_unit hp,r,hr,?_⟩
  rw [point,polar,he,normal,smul_inv_smul₀ hp.ne',h.plane_raw]

theorem tube_nhds {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ Ioo lower upper) :
    point s n r ∈ interior (tube s) := by
  let p := point s n r
  have hb := Ioo_subset_Icc_self hr
  have hp : 0 < magnitude s p := (h.magnitude_point hn hb).symm ▸ (h.frame hn hb).positive
  have hc := (continuous_magnitude s).continuousAt (x := p)
  have hc' : ContinuousAt (normal s) p :=
    (hc.inv₀ hp.ne').smul (continuous_raw s).continuousAt
  have hl : radius s (normal s p) lower < magnitude s p := by
    unfold p
    rw [h.normal_point hn hb,h.magnitude_point hn hb]
    exact h.radius_mono hn (left_mem_Icc.mpr lower_lt_upper.le) hb hr.1
  have hu : magnitude s p < radius s (normal s p) upper := by
    unfold p
    rw [h.normal_point hn hb,h.magnitude_point hn hb]
    exact h.radius_mono hn hb (right_mem_Icc.mpr lower_lt_upper.le) hr.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hc (lt_mem_nhds hp),
    ((continuous_radius s lower).continuousAt.comp hc').eventually_lt hc hl,
    hc.eventually_lt ((continuous_radius s upper).continuousAt.comp hc') hu] with q hq h₁ h₂
  exact h.tube_mem hq h₁.le h₂.le

theorem tube_square : tube s ⊆ square := by
  rintro p ⟨n,hn,r,hr,rfl⟩
  exact (h.frame hn hr).interior

end Small
end CQL.Cycling.Hopf
