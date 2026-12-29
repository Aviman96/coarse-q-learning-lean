module

public import CQL.CorankOne.Coordinates
public import CQL.CorankOne.Scalar
public import CQL.FoldIndex.Persistence

/-! # The transverse parameter as a function of one scalar coordinate -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter Function Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H B : E → E} {u : E →L[ℝ] ℝ} {p : E}

/-- The parameter of any nearby solution equals the scalar height.
The zero coordinate recovers the original point. -/
def SectionAt (H B : E → E) (u : E →L[ℝ] ℝ) (p : E) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (p,(0:ℝ)), family H B y = 0 →
    f (u (y.1-p)) = y.2 ∧ (u (y.1-p) = 0 → y.1 = p)

theorem section_exists [FiniteDimensional ℝ E]
    (h : ContDiff ℝ ∞ H) (k : ContDiff ℝ ∞ B) (hz : H p = 0)
    (hu : Detects (fderiv ℝ H p) u)
    (hb : B p ∉ LinearMap.range (fderiv ℝ H p).toLinearMap)
    (hi : ∀ᶠ y in 𝓝 p, H y = 0 → y = p) :
    ∃ (f : ℝ → ℝ) (a : ℝ), 0 < a ∧ SectionAt H B u p f ∧ f 0 = 0 ∧
      ContinuousOn f (Ioo (-a) a) ∧ ∀ z ∈ Ioo (-a) a, f z = 0 → z = 0 := by
  obtain ⟨g,hg,hc,hl,hr⟩ := inverse h k hz hu hb
  let f := fun t : ℝ => (g (0,t)).2
  have he : SectionAt H B u p f := by
    filter_upwards [hl] with y hy h0
    rw [augment,h0] at hy
    refine ⟨congrArg Prod.snd hy,fun h1 => ?_⟩
    rw [h1,show ((0:E),(0:ℝ)) = (0:E × ℝ) from rfl,hg] at hy
    exact (congrArg Prod.fst hy).symm
  have hf : f 0 = 0 := congrArg Prod.snd hg
  have hline : Continuous (fun t : ℝ => ((0:E),t)) := continuous_const.prodMk continuous_id
  have hg' : ContinuousAt (fun t : ℝ => g (0,t)) 0 :=
    (show ContinuousAt g ((0:E),(0:ℝ)) from hc.self_of_nhds).comp
      (f := fun t : ℝ => ((0:E),t)) hline.continuousAt
  have hp : Tendsto (fun t : ℝ => (g (0,t)).1) (𝓝 0) (𝓝 p) := by
    have hl' : Tendsto (fun t : ℝ => (g (0,t)).1) (𝓝 0) (𝓝 (g 0).1) := hg'.fst
    simpa only [hg] using hl'
  have ht : Tendsto (fun t : ℝ => ((0:E),t)) (𝓝 0) (𝓝 0) :=
    hline.continuousAt
  have ha : ∀ᶠ t in 𝓝 0, ContinuousAt f t ∧ (f t = 0 → t = 0) := by
    filter_upwards [hp.eventually hi,ht.eventually hc,ht.eventually hr] with t hx hct hrt
    refine ⟨(hct.comp (f := fun t : ℝ => ((0:E),t)) hline.continuousAt).snd,fun ht₀ => ?_⟩
    have hx₀ : H (g (0,t)).1 = 0 := by
      have h' : H (g (0,t)).1 + f t • B (g (0,t)).1 = 0 := congrArg Prod.fst hrt
      simpa only [ht₀,zero_smul,add_zero] using h'
    have h' : u ((g (0,t)).1-p) = t := congrArg Prod.snd hrt
    rw [hx hx₀,sub_self,map_zero] at h'
    exact h'.symm
  obtain ⟨a,ha',hsub⟩ := Metric.mem_nhds_iff.mp ha
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hsub
  exact ⟨f,a,ha',he,hf,fun _ ht' => (hsub ht').1.continuousWithinAt,fun _ ht' => (hsub ht').2⟩

theorem both_signs {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (he : SectionAt H B u p f)
    (hp : FoldIndex.Persists (family H B) (p,0)) :
    (∃ x ∈ Ioo (-a) a, f x < 0) ∧ (∃ y ∈ Ioo (-a) a, 0 < f y) := by
  let q := fun y : E × ℝ => u (y.1-p)
  have hc : Continuous q := u.continuous.comp (continuous_fst.sub continuous_const)
  have h0 : q (p,0) = 0 := by simp [q]
  have hs : ∀ᶠ y in 𝓝 (p,(0:ℝ)), q y ∈ Ioo (-a) a := hc.continuousAt.eventually
    (eventually_mem_set.mpr (Ioo_mem_nhds (by rw [h0]; exact neg_lt_zero.mpr ha)
      (by rw [h0]; exact ha)))
  obtain ⟨U,hu,V,hv,hsub⟩ := mem_nhds_prod_iff.mp (hs.and he)
  have het : ∀ᶠ t in 𝓝 (0:ℝ), ∃ x ∈ Ioo (-a) a, f x = t := by
    filter_upwards [hv,hp U hu] with t ht ht'
    obtain ⟨x,hx,hx'⟩ := ht'
    have h := hsub (show (x,t) ∈ U ×ˢ V from ⟨hx,ht⟩)
    exact ⟨_,h.1,(h.2 hx').1⟩
  obtain ⟨_,h₁,x,hx,rfl⟩ := ((frequently_lt_nhds (0:ℝ)).and_eventually het).exists
  obtain ⟨_,h₂,y,hy,rfl⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually het).exists
  exact ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩

end CQL.CorankOne
