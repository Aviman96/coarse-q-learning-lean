module

public import CQL.Math.ReturnSigns
public import CQL.Math.ExtendPeriod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An exact return from a rectangle of radii and times

Apply the mean value theorem to the corrected radial drift for the
two extreme radii. Simultaneous zero of the ordinate and the change
in corrected radius gives equality of the endpoints on the positive ray.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarReturn
open Set Metric CQL.Persistence

def Cycle (F : Plane → Plane) : Prop :=
  ∃ z : ℝ → Plane, (∀ t, HasDerivAt z (F (z t)) t) ∧
    (∃ T > (0:ℝ), Function.Periodic z T) ∧ ∃ t, z t ≠ z 0

def Along (F : Plane → Plane) (W L : Plane → ℝ) (s : ℝ) : Prop :=
  ∀ (v : ℝ → Plane) (t : ℝ), HasDerivAt v (F (v t)) t →
    HasDerivAt (fun x => W (v x)) (s^2 * L (v t)) t

theorem return_arc {a b c d R s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R)
    (hc : 0 < c) (hcd : c ≤ d) (hs : 0 < s)
    {F G : Plane → Plane} {Φ : ℝ → Plane → Plane}
    (hg : ContDiff ℝ 1 G) (he : EqOn G F (closedBall 0 R))
    (hf : Forward (closedBall 0 (R+1)) G Φ)
    {W L : Plane → ℝ} (hw : Continuous W) (hin : InjOn (fun r => W (r,0)) (Ioo 0 R))
    (hd : Along F W L s)
    (ht : Sides a b c d R L (fun p => Φ p.2 (p.1,0))) : Cycle F := by
  let D := closedBall (0:Plane) (R+1)
  have hk : IsCompact D := isCompact_closedBall _ _
  let u (r t : ℝ) := Φ t (r,0)
  have hm (r) (hr : r ∈ Icc a b) : (r,(0:ℝ)) ∈ D := by
    have hr' := ha.trans_le hr.1
    rw [show D = closedBall (0:Plane) (R+1) by rfl,mem_closedBall,dist_zero_right,
      Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr',norm_zero,max_eq_left hr'.le]
    exact (hr.2.trans hb.le).trans (le_add_of_nonneg_right zero_le_one)
  have hsol (r) (hr : r ∈ Icc a b) : Solution D G (u r) := hf.sol _ (hm r hr)
  have hu (r) (hr : r ∈ Icc a b) : u r 0 = (r,0) := hf.zero _ (hm r hr)
  have hj (r) (hr : r ∈ Icc a b) (t) (ht' : t ∈ Icc 0 d) : G (u r t) = F (u r t) :=
    he (show u r t ∈ closedBall 0 R from mem_closedBall_zero_iff.mpr
      (ht (r,t) ⟨⟨hr.1,ht'.1⟩,⟨hr.2,ht'.2⟩⟩).1.le)
  let f (p : Plane) := W (u p.1 p.2) - W (p.1,0)
  let g (p : Plane) := (u p.1 p.2).2
  have hcont : ContinuousOn (fun p : Plane => u p.1 p.2) (Icc (a,c) (b,d)) :=
    (hf.continuous hk (fun _ _ => hg.contDiffAt)).comp
      (f := fun p : Plane => (p.2,(p.1,(0:ℝ)))) (by fun_prop)
      (fun p hp => ⟨hc.le.trans hp.1.2,hm _ ⟨hp.1.1,hp.2.1⟩⟩)
  have hfc : ContinuousOn f (Icc (a,c) (b,d)) :=
    (hw.comp_continuousOn hcont).sub (hw.comp_continuousOn (by fun_prop))
  have hslope (r) (hr : r ∈ Icc a b) (t) (hy : t ∈ Icc c d) :
      ∃ q ∈ Ioo 0 t, s^2 * L (u r q) = f (r,t) / t := by
    have hd' (q) (hq : q ∈ Ioo 0 t) : HasDerivAt (fun x => W (u r x))
        (s^2 * L (u r q)) q := by
      apply hd
      rw [← hj _ hr _ ⟨hq.1.le,hq.2.le.trans hy.2⟩]
      exact ((hsol _ hr).curve _ hq.1.le).hasDerivAt (Ici_mem_nhds hq.1)
    have hcc : ContinuousOn (fun x => W (u r x)) (Icc 0 t) :=
      hw.comp_continuousOn ((hsol _ hr).curve.continuousOn.mono Icc_subset_Ici_self)
    simpa only [hu r hr,sub_zero,f] using exists_hasDerivAt_eq_slope
      (fun x => W (u r x)) (fun x => s^2 * L (u r x)) (hc.trans_le hy.1) hcc hd'
  have hl (t) (hy : t ∈ Icc c d) : f (a,t) < 0 := by
    obtain ⟨q,hq,heq⟩ := hslope a (left_mem_Icc.mpr hab) t hy
    have hl := (ht (a,q) ⟨⟨le_rfl,hq.1.le⟩,⟨hab,hq.2.le.trans hy.2⟩⟩).2.2.2.2.1 rfl
    have hn : f (a,t) / t < 0 := heq ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos hs) hl
    simpa only [zero_mul] using (div_lt_iff₀ (hc.trans_le hy.1)).mp hn
  have hh (t) (hy : t ∈ Icc c d) : 0 < f (b,t) := by
    obtain ⟨q,hq,heq⟩ := hslope b (right_mem_Icc.mpr hab) t hy
    have hp := (ht (b,q) ⟨⟨hab,hq.1.le⟩,⟨le_rfl,hq.2.le.trans hy.2⟩⟩).2.2.2.2.2 rfl
    exact (div_pos_iff_of_pos_right (hc.trans_le hy.1)).mp
      (heq ▸ mul_pos (sq_pos_of_pos hs) hp)
  have hlo (r) (hr : r ∈ Icc a b) : g (r,c) < 0 :=
    (ht (r,c) ⟨⟨hr.1,hc.le⟩,⟨hr.2,hcd⟩⟩).2.2.1 rfl
  have hhi (r) (hr : r ∈ Icc a b) : 0 < g (r,d) :=
    (ht (r,d) ⟨⟨hr.1,hc.le.trans hcd⟩,⟨hr.2,le_rfl⟩⟩).2.2.2.1 rfl
  obtain ⟨r,hr,t,hy,hx,hz⟩ :=
    signed_rectangle hab hcd hfc (show ContinuousOn g _ from hcont.snd) hl hh hlo hhi
  have ht' := ht (r,t) ⟨⟨hr.1,hc.le.trans hy.1⟩,⟨hr.2,hy.2⟩⟩
  have hsx : (u r t).1 ∈ Ioo 0 R :=
    ⟨ht'.2.1 hy.1,(le_abs_self _).trans_lt ((norm_fst_le (u r t)).trans_lt ht'.1)⟩
  have heq : u r t = (r,0) := by
    have hz' : (u r t).2 = 0 := hz
    refine Prod.ext (hin hsx ⟨ha.trans_le hr.1,hr.2.trans_lt hb⟩ ?_) hz'
    change W ((u r t).1,0) = W (r,0)
    rw [show ((u r t).1,(0:ℝ)) = u r t from Prod.ext rfl hz'.symm]
    exact sub_eq_zero.mp hx
  obtain ⟨z,hz',hp,hzu⟩ := periodic_of_return hk hg (hsol r hr)
    (hc.trans_le hy.1) (heq.trans (hu _ hr).symm)
    (fun q hq => hj r hr q ⟨hq.1,hq.2.trans hy.2⟩)
  refine ⟨z,hz',⟨t,hc.trans_le hy.1,hp⟩,c,?_⟩
  rw [hzu hc.le,hzu (le_refl 0),hu _ hr]
  intro hen
  exact (hlo r hr).ne (congrArg Prod.snd hen)

end CQL.PlanarReturn
