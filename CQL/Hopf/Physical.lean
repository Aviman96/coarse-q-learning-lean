module

public import CQL.Hopf.Periodic
public import CQL.Hopf.Clock
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical coordinates and a transverse ray for (E.7)

The section coordinate is the signed displacement in the printed X direction.
The angular clock is used only to construct solutions. The vector field and
the hitting times in the conclusions refer to the original time.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter
open scoped Topology

def point (s : ℝ) (n : Pair) (r : ℝ) := toPlane s (polar s n r)

def motion (s : ℝ) (n : Pair) (r c d : ℝ) : Pair :=
  toVelocity s ((dr s n r*d+c*da s n r) • n + (radius s n r*c) • spin n)

def offset (s x : ℝ) := s * radius s axis x

def cut (x : ℝ) : Pair := (1/2+x,1/2+x/2)

def ray := cut '' Ioi 0

def crosses (β : Sensitivity) (p : Pair) : Prop :=
  (planarDrift β p).1 < 2*(planarDrift β p).2

theorem point_axis (s r : ℝ) : point s axis r = cut (offset s r) := by
  apply Prod.ext <;> simp [point,toPlane,polar,axis,mid,cut,offset]; ring

theorem offset_deriv (s r : ℝ) :
    HasStrictDerivAt (offset s) (s*dr s axis r) r := by
  have hc : ContDiff ℝ 1 (offset s) := by unfold offset radius; fun_prop
  exact hc.contDiffAt.hasStrictDerivAt ((radius_partial s axis r).const_mul _) one_ne_zero

theorem point_deriv {N : ℝ → Pair} {r : ℝ → ℝ} {I : Set ℝ} {c t d : ℝ} (s : ℝ)
    (hn : HasDerivWithinAt N (c • spin (N t)) I t)
    (hr : HasDerivWithinAt r d I t) :
    HasDerivWithinAt (fun q => point s (N q) (r q)) (motion s (N t) (r t) c d) I t :=
  toPlane_deriv s (polar_deriv s hn hr)

theorem speed_continuous {s : ℝ} (h : Small s) {Y : ℝ → ℝ} (hc : Continuous Y)
    (hm : ∀ t, Y t ∈ band) : Continuous (fun t => speed s (direction t) (Y t)) := by
  rw [continuous_iff_continuousAt]
  exact fun t => (h.frame (direction_unit t) (hm t)).smoothS.continuousAt.comp
    (f := fun t => ((direction t,Y t),s)) (by fun_prop)

namespace Small

variable {s : ℝ} (h : Small s)
include h

theorem offset_pos {r : ℝ} (hr : r ∈ band) : 0 < offset s r :=
  mul_pos h.1 (h.frame axis_unit hr).positive

theorem motion_planar {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    motion s n r (speed s n r) (speed s n r*flow s n r) =
      planarDrift (beta s) (point s n r) := by
  have hf := h.frame hn hr
  rw [point,scaled_eq _ _ hf.regular, scaled_eq_polar _ hn _ hf.positive.ne'
    hf.monotone.ne' (h.speed_pos hn hr).ne',smul_add,smul_smul,smul_smul]
  unfold motion
  rw [mul_add,mul_comm (speed s n r) (radius s n r),
    mul_left_comm (speed s n r) (dr s n r)]

theorem crosses_axis {r : ℝ} (hr : r ∈ band) :
    crosses (beta s) (cut (offset s r)) := by
  rw [crosses,← point_axis,← h.motion_planar axis_unit hr]
  have hp := mul_pos h.1 (mul_pos (h.frame axis_unit hr).positive (h.speed_pos axis_unit hr))
  change 0 < s * (radius s axis r * speed s axis r) at hp
  simp only [motion,toVelocity,mid,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,spin,show axis.1 = 1 from rfl,show axis.2 = 0 from rfl]
  linarith

theorem ray_iff {n : Pair} {r : ℝ} (hn : n ∈ unit) (hr : r ∈ band) :
    point s n r ∈ ray ↔ n = axis := by
  constructor
  · rintro ⟨x,hx,he⟩
    change 0 < x at hx
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    simp only [point,toPlane,mid,polar,cut,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e₁ e₂
    have hp : 0 < s * radius s n r := mul_pos h.1 (h.frame hn hr).positive
    have hz : n.2 = 0 := (mul_eq_zero.mp (show s * radius s n r * n.2 = 0 by
      linarith)).resolve_left hp.ne'
    have hpos : 0 < n.1 := pos_of_mul_pos_right (show 0 < s * radius s n r * n.1 by
      linarith) hp.le
    change n.1^2+n.2^2/3 = 1 at hn
    rw [hz] at hn
    exact Prod.ext (show n.1 = 1 by nlinarith) hz
  · rintro rfl
    exact ⟨_,h.offset_pos hr,(point_axis _ _).symm⟩

theorem physical_deriv {Y : ℝ → ℝ} {T : ℝ ≃o ℝ} {I : Set ℝ}
    (hT : ∀ u ∈ I, HasDerivAt T.symm (speed s (direction (T.symm u)) (Y (T.symm u))) u)
    (hm : MapsTo T.symm I I)
    (hb : MapsTo Y I band)
    (hd : ∀ t ∈ I, HasDerivWithinAt Y (flow s (direction t) (Y t)) I t)
    (u : ℝ) (hu : u ∈ I) :
    HasDerivWithinAt (fun q => point s (direction (T.symm q)) (Y (T.symm q)))
      (planarDrift (beta s) (point s (direction (T.symm u)) (Y (T.symm u)))) I u := by
  have hn := (direction_deriv _).scomp u (hT u hu)
  have hy := (hd _ (hm hu)).comp u (hT u hu).hasDerivWithinAt hm
  rw [mul_comm] at hy
  rw [← h.motion_planar (direction_unit _) (hb (hm hu))]
  exact point_deriv s hn.hasDerivWithinAt hy

end Small
end CQL.Cycling.Hopf
