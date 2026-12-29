module

public import CQL.Hopf.Cycle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Period and amplitude near the Hopf point

The estimates hold for every periodic solution constructed in the scaled
annulus. In the printed coordinates the squared radius divided by β−8 tends
uniformly in phase to 27/776.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter PlanarReturn
open scoped Topology

/-- X² + Y² in the centered coordinates of Appendix E.4. -/
def radiusSq (p : Pair) : ℝ := energy (p.1-1/2,2*(p.2-1/2)-(p.1-1/2))

theorem radiusSq_point {s r : ℝ} {n : Pair} (hs : 0 < s) (hn : n ∈ unit) :
    radiusSq (point s n r) / ((beta s:ℝ)-8) = radius s n r ^ 2 / (8*k) := by
  have he : radiusSq (point s n r) = s^2*radius s n r^2 := by
    change n.1^2+n.2^2/3 = 1 at hn
    simp only [point,toPlane,polar,mid,radiusSq,energy,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (s^2*radius s n r^2)*hn
  rw [he,show (beta s:ℝ)-8 = 8*k*s^2 by change 8+8*k*s^2-8 = _; ring]
  have := k_pos
  field_simp

variable {s : ℝ} {Y : ℝ → ℝ} {T : ℝ ≃o ℝ} {ε : ℝ}

theorem Branch.extrema (hy : Branch s Y) (hs : 0 < s) :
    ∃ a b, L ((direction a,Y a),s) = 0 ∧ L ((direction b,Y b),s) = 0 ∧
      ∀ t, Y t ∈ Icc (Y a) (Y b) := by
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr turn_pos.le)
    hy.cont.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr turn_pos.le)
    hy.cont.continuousOn
  have hm (t : ℝ) : Y t ∈ Icc (Y a) (Y b) := by
    have ht := Ico_subset_Icc_self (toIcoMod_mem_Ico' turn_pos t)
    have he : Y (toIcoMod turn_pos 0 t) = Y t := hy.periodic.sub_zsmul_eq _
    rw [← he]
    exact ⟨ha ht,hb ht⟩
  have hmin : IsLocalMin Y a := .of_forall fun t => (hm t).1
  have hmax : IsLocalMax Y b := .of_forall fun t => (hm t).2
  exact ⟨a,b,(mul_eq_zero.mp (hmin.hasDerivAt_eq_zero (hy.deriv a))).resolve_left
    (sq_pos_of_pos hs).ne',(mul_eq_zero.mp (hmax.hasDerivAt_eq_zero (hy.deriv b))).resolve_left
    (sq_pos_of_pos hs).ne',hm⟩

theorem zeros_near (he : 0 < ε) : ∀ᶠ s in 𝓝 (0:ℝ), ∀ z ∈ unit ×ˢ annulus,
    L (z.2,s) = 0 → |radius s z.1 z.2.2 ^ 2 / (8*k) - 27/776| < ε := by
  apply compact_test (compact_unit.prod compact_annulus)
  intro z hz
  rw [← nhds_prod_eq]
  let f (p : (Pair × X) × ℝ) := |R ((p.1.1,p.1.2.2),p.2)^2/(8*k)-27/776|
  have hc : Continuous f := by unfold f; fun_prop
  by_cases h : L (z.2,0) = 0
  · have eq : z.2.2^2 = 1 := by
      have hh := rate_zero hz.2.1 z.2.2
      change rate 0 z.2.1 z.2.2 = 0 at h
      rw [h] at hh
      have hz' : 0 < z.2.2 := by linarith [hz.2.2.1]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity))).symm
    have hf : f (z,0) < ε := by
      norm_num [f,R,eq,k]
      exact he
    exact (hc.continuousAt.eventually (gt_mem_nhds hf)).mono (fun _ hv _ => hv)
  · have hl := (zero_smooth _ hz.2).2.continuousAt.comp (x := (z,(0:ℝ)))
      (f := fun p : (Pair × X) × ℝ => (p.1.2,p.2)) (by fun_prop)
    exact (hl.eventually_ne h).mono (fun _ hv h' => (hv h').elim)

theorem amplitude_near (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ Y, Branch s Y → ∀ T t,
      |radiusSq (path s Y T t) / ((beta s:ℝ)-8) - 27/776| < ε := by
  filter_upwards [eventually_small,mem_nhdsWithin_of_mem_nhds (zeros_near he)]
    with s h hz Y hy T t
  obtain ⟨a,b,ha,hb,hm⟩ := hy.extrema h.1
  let n := direction (T.symm t)
  have hn : n ∈ unit := direction_unit _
  have bound (x : ℝ) (hx : L ((direction x,Y x),s) = 0) :=
    abs_lt.mp (hz (n,(direction x,Y x)) ⟨hn,direction_unit _,hy.band_mem _⟩ hx)
  have mono : MonotoneOn (fun r => radius s n r ^ 2 / (8*k)) band :=
    fun r hr u hu hru => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (h.frame hn hr).positive.le
        ((h.radius_mono hn).monotoneOn hr hu hru) 2) (mul_nonneg (by norm_num) k_pos.le)
  rw [path,radiusSq_point h.1 hn,abs_lt]
  exact ⟨(bound a ha).1.trans_le (sub_le_sub
    (mono (hy.band_mem _) (hy.band_mem _) (hm (T.symm t)).1) le_rfl),
    lt_of_le_of_lt (sub_le_sub
    (mono (hy.band_mem _) (hy.band_mem _) (hm (T.symm t)).2) le_rfl) (bound b hb).2⟩

theorem shrinking (he : 0 < ε) : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ annulus, dist (QR (x,s)) center < ε := by
  apply compact_test compact_annulus
  intro x _
  rw [← nhds_prod_eq]
  have hm : QR (x,0) = center := by simp [QR,center,toPlane]
  exact (QR_smooth.continuous.continuousAt.dist continuousAt_const)
    (gt_mem_nhds (show dist (QR (x,0)) center < ε by simpa [hm] using he))

theorem period_near (he : 0 < ε) : ∀ᶠ s in 𝓝 (0:ℝ),
    ∀ Y T, Clock (tempo s Y) T → Branch s Y → |T turn - turn| < ε := by
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ annulus, |(S (x,s))⁻¹*turn - turn| < ε := by
    apply compact_test compact_annulus
    intro x hx
    rw [← nhds_prod_eq]
    have hc := (zero_smooth x hx).1.continuousAt.inv₀ (by simp [S])
    have hd : ContinuousAt (fun p => |(S p)⁻¹*turn - turn|) (x,0) := by
      exact ((hc.mul continuousAt_const).sub continuousAt_const).abs
    exact hd (gt_mem_nhds (by simpa [S] using he))
  filter_upwards [hh] with s h Y T ht hy
  obtain ⟨t,_,hv⟩ := exists_hasDerivAt_eq_slope T (fun q => (tempo s Y q)⁻¹) turn_pos
    T.continuous.continuousOn (fun q _ => ht.deriv q)
  rw [ht.zero,sub_zero,sub_zero] at hv
  have heq : (S ((direction t,Y t),s))⁻¹*turn = T turn :=
    (eq_div_iff turn_pos.ne').mp hv
  rw [← heq]
  exact h _ ⟨direction_unit _,hy.band_mem _⟩

end CQL.Cycling.Hopf
