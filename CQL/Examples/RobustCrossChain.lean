module

public import CQL.Math.PlanarCross
public import CQL.Examples.RobustTree
public import CQL.Dynamics.JointHistoryIntegral
import Mathlib.Tactic.Linarith

/-!
# Vertical crossings on compact joint chain sets

December 24, F.3, p. 109, lines 6309–6318. An alternative to the
periodic enclosure argument. All chains remain in the original joint
space. Only the observations on complete trajectories are planar.
-/

@[expose] public section
noncomputable section

open Set
open CQL.Cycling.Robust (Square)

namespace CQL.IsJointChainSet

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  {hK : IsJointChainSet T β K} {x f : (Valuation S × Valuation S) → ℝ}
  {a b : Valuation S × Valuation S} {c : ℝ}

/-- At each level between two observed values there is a point where
the velocity is nonnegative, provided the upper endpoint is stationary. -/
private theorem contact (hd : hK.HasRate x f) (hc : ContinuousOn x K)
    (ha : a ∈ K) (hb : b ∈ K) (hz : f b = 0) (h : c ∈ Icc (x a) (x b)) :
    ∃ z ∈ K, x z = c ∧ 0 ≤ f z := by
  rcases h.2.eq_or_lt with he | hl
  · exact ⟨b,hb,he.symm,hz.ge⟩
  by_contra! hneg
  exact hl.not_ge (hd.sublevel hc hneg ha h.1 hb)

/-- At the left and right extremes of the projected set, a negative
coefficient relating horizontal acceleration to vertical speed forces
opposite vertical directions. -/
private theorem direction (hd : hK.HasRate x f) (ha : a ∈ K) (hm : IsMinOn x K a)
    {d y : ℝ} (hd0 : d < 0)
    (ht : HasDerivAt (fun t => f (hK.orbit a t)) (d * y) 0) : y ≤ 0 := by
  have he := PlanarCross.acceleration_nonneg (hd a ha) ht (fun t => by
    rw [(hK.orbit_spec ha).1]
    exact hm ((hK.orbit_spec ha).2.1 t))
  exact le_of_not_gt fun h => (mul_neg_of_neg_of_pos hd0 h).not_ge he

/-- An observation in the open square, following the planar field on the
joint set. At a horizontal turning point the horizontal acceleration is
a strictly negative multiple of the vertical velocity. -/
structure PlanarObservation (hK : IsJointChainSet T β K) (P : (Valuation S × Valuation S) → ℝ × ℝ)
    (F : ℝ × ℝ → ℝ × ℝ) : Prop where
  continuous : ContinuousOn P K
  interior : MapsTo P K Square
  rate : hK.HasRate (fun z => (P z).1) (fun z => (F (P z)).1)
  turn : ∀ z ∈ K, (F (P z)).1 = 0 → ∃ d : ℝ, d < 0 ∧
    HasDerivAt (fun t => (F (P (hK.orbit z t))).1) (d * (F (P z)).2) 0

variable {P : (Valuation S × Valuation S) → ℝ × ℝ} {F : ℝ × ℝ → ℝ × ℝ}

/-- Each side occurs on the very same vertical section as the sole
equilibrium. The equilibrium itself is excluded from the observed set. -/
theorem PlanarObservation.straddle (h : hK.PlanarObservation P F)
    (hc : ContinuousOn F Square)
    (ha : ∀ q ∈ Ioo (0:ℝ) 1, StrictAntiOn (fun r => (F (q,r)).1) (Ioo (0:ℝ) 1))
    {p : ℝ × ℝ} (hu : ∀ w ∈ Square, F w = 0 → w = p)
    (hn : ∀ z ∈ K, P z ≠ p) :
    (∃ z ∈ K, (P z).1 = p.1 ∧ (P z).2 < p.2) ∧
    ∃ z ∈ K, (P z).1 = p.1 ∧ p.2 < (P z).2 := by
  let x (z : (Valuation S × Valuation S)) := (P z).1
  let y (z : (Valuation S × Valuation S)) := (P z).2
  let f (z : (Valuation S × Valuation S)) := (F (P z)).1
  have hd : hK.HasRate x f := h.rate
  have nd : hK.HasRate (fun z => -x z) (fun z => -f z) :=
    fun z hz t => (hd z hz t).neg
  have cx : ContinuousOn x K := h.continuous.fst
  have cy : ContinuousOn y K := h.continuous.snd
  obtain ⟨l,hl,hlo⟩ := hK.compact.exists_isMinOn hK.nonempty cx
  obtain ⟨r,hr,hhi⟩ := hK.compact.exists_isMaxOn hK.nonempty cx
  obtain ⟨u,hu',hbot⟩ := hK.compact.exists_isMinOn hK.nonempty cy
  obtain ⟨v,hv,htop⟩ := hK.compact.exists_isMaxOn hK.nonempty cy
  have z₁ := hd.eq_zero hl hlo
  have z₂ : -f r = 0 := nd.eq_zero hr hhi.neg
  have z₃ := neg_eq_zero.mp z₂
  let X := Icc (x l) (x r)
  let Y := Icc (y u) (y v)
  have hx : X ⊆ Ioo (0:ℝ) 1 := fun _ hq =>
    ⟨(h.interior hl).1.1.trans_le hq.1, hq.2.trans_lt (h.interior hr).1.2⟩
  have hy : Y ⊆ Ioo (0:ℝ) 1 := fun _ hq =>
    ⟨(h.interior hu').2.1.trans_le hq.1, hq.2.trans_lt (h.interior hv).2.2⟩
  have hrect : X ×ˢ Y ⊆ Square := Set.prod_mono hx hy
  have hm (z) (hz : z ∈ K) : P z ∈ X ×ˢ Y := ⟨⟨hlo hz,hhi hz⟩,hbot hz,htop hz⟩
  have signs (q) (hq : q ∈ X) :
      (∃ z ∈ K, (P z).1 = q ∧ (F (P z)).1 ≤ 0) ∧
      ∃ z ∈ K, (P z).1 = q ∧ 0 ≤ (F (P z)).1 := by
    obtain ⟨z,hz,hq',hf⟩ := contact nd cx.neg hr hl (neg_eq_zero.mpr z₁)
      (c := -q) ⟨neg_le_neg hq.2,neg_le_neg hq.1⟩
    exact ⟨⟨z,hz,neg_inj.mp hq',neg_nonneg.mp hf⟩,contact hd cx hl hr z₃ hq⟩
  obtain ⟨d,hd0,dl⟩ := h.turn l hl z₁
  obtain ⟨e,he0,dr⟩ := h.turn r hr z₃
  have hl' : (F (P l)).2 ≤ 0 := direction hd hl hlo hd0 dl
  have hr' : 0 ≤ (F (P r)).2 := by
    apply neg_nonpos.mp
    apply direction nd hr hhi.neg he0
    rw [mul_neg]
    exact dr.neg
  obtain ⟨w,hw,h0⟩ := PlanarCross.exists_zero (hc.mono hrect)
    (fun q hq => (ha q (hx hq)).mono hy) (fun q hq => by
      obtain ⟨⟨z,hz,eqz,fz⟩,z',hz',eqz',fz'⟩ := signs q hq
      exact ⟨⟨(P z).2,(hm z hz).2,by rw [← eqz]; exact fz⟩,
        ⟨(P z').2,(hm z' hz').2,by rw [← eqz']; exact fz'⟩⟩)
    ⟨P l,hm l hl,z₁,hl'⟩ ⟨P r,hm r hr,z₃,hr'⟩
  have eq := hu w (hrect hw) h0
  subst p
  obtain ⟨⟨z,hz,eqz,fz⟩,z',hz',eqz',fz'⟩ := signs w.1 hw.1
  have cmp (b) (hb : b ∈ K) (he : (P b).1 = w.1) :
      (P b).2 ≤ w.2 ↔ 0 ≤ (F (P b)).1 := by
    have H := (ha _ (hx hw.1)).le_iff_ge (hy hw.2) (h.interior hb).2
    rw [Prod.mk.eta,h0,← he] at H
    exact H.symm
  have low := (cmp z' hz' eqz').mpr fz'
  have high : w.2 ≤ (P z).2 := by
    have H := (ha _ (hx hw.1)).le_iff_ge (h.interior hz).2 (hy hw.2)
    rw [Prod.mk.eta,h0,← eqz] at H
    exact H.mp fz
  exact ⟨⟨z',hz',eqz',low.lt_of_ne (fun he => hn _ hz' (Prod.ext eqz' he))⟩,
    z,hz,eqz,high.lt_of_ne (fun he => hn _ hz (Prod.ext eqz he.symm))⟩

end CQL.IsJointChainSet
