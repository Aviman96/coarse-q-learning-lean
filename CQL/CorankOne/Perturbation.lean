module

public import CQL.CorankOne.Height
public import CQL.IndexSymmetry.Replacement

/-! # A regular linear tilt through an isolated zero -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter Function Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H B : E → E} {u : E →L[ℝ] ℝ} {p : E} {c : ℝ}

def tilt (H B : E → E) (u : E →L[ℝ] ℝ) (p : E) (c : ℝ) (x : E) : E :=
  H x + (c * u (x-p)) • B x

theorem tilt_zero (hz : H p = 0) : tilt H B u p c p = 0 := by
  simp [tilt,hz]

theorem tilt_smooth (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (tilt H B u p c) :=
  h.add ((contDiff_const.mul (u.contDiff.comp (contDiff_id.sub contDiff_const))).smul k)

theorem tilt_regular (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B)
    (hu : Detects (fderiv ℝ H p) u)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap) (hc : c ≠ 0) :
    Injective (fderiv ℝ (tilt H B u p c) p) := by
  have ha := (u.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)).const_mul c
  have hd := (h.differentiable (by simp) p).hasFDerivAt.add
    (ha.smul (k.differentiable (by simp) p).hasFDerivAt)
  apply perturbed_injective hu hb hc
  intro v
  rw [show fderiv ℝ (tilt H B u p c) p = _ from hd.fderiv]
  simp [smul_eq_mul]

theorem uniform_tilt {P : E × ℝ → Prop} (hp : ∀ᶠ y in 𝓝 (p,(0:ℝ)), P y) :
    ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, P (x,t * (c * u (x-p))) := by
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨r,hr,hV⟩ := Metric.mem_nhds_iff.mp hv
  have he : Continuous (fun x => c * u (x-p)) :=
    continuous_const.mul (u.continuous.comp (continuous_id.sub continuous_const))
  have ha : ∀ᶠ x in 𝓝 p, c * u (x-p) ∈ ball (0:ℝ) r := he.continuousAt.eventually
    (eventually_mem_set.mpr (by simpa using ball_mem_nhds (0:ℝ) hr))
  filter_upwards [hu,ha] with x hx hx'
  intro t ht
  apply hsub
  refine ⟨hx,hV ?_⟩
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  rw [mem_ball,dist_zero_right,Real.norm_eq_abs] at hx'
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hx'

theorem separating_tilt [FiniteDimensional ℝ E]
    (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B) (hz : H p = 0)
    (hu : Detects (fderiv ℝ H p) u)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap)
    (hi : ∀ᶠ y in 𝓝 p, H y = 0 → y = p)
    (hp : FoldIndex.Persists (family H B) (p,0)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1,
      H x + t • (tilt H B u p c x - H x) = 0 → x = p := by
  obtain ⟨f,a,ha,he,h₀,hc,hn⟩ := section_exists h k hz hu hb hi
  obtain ⟨hm,hp'⟩ := both_signs ha he hp
  obtain ⟨b,hb',hs⟩ := tilt_sign hc h₀ hn hm hp'
  refine ⟨b,hb',?_⟩
  have ht : Continuous (fun x => u (x-p)) := u.continuous.comp (continuous_id.sub continuous_const)
  have he' : ∀ᶠ x in 𝓝 p, u (x-p) ∈ Ioo (-a) a := ht.continuousAt.eventually
    (eventually_mem_set.mpr (by simpa using Ioo_mem_nhds (neg_lt_zero.mpr ha) ha))
  filter_upwards [he',uniform_tilt (u := u) (c := b) he] with x hx hy
  intro t ht' h0
  rw [tilt,add_sub_cancel_left,smul_smul] at h0
  have hf := hy t ht' h0
  exact hf.2 (hs _ hx t ht'.1 hf.1)

end CQL.CorankOne
