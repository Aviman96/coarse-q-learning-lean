module

public import CQL.PlanarChains.Side

/-!
# Displacement and direction on a transverse half interval

The identity germ would give an open set of returning points. On
the chosen side orient the coordinate away from the periodic orbit.
The first return preserves positivity and is strictly above or
strictly below the diagonal on a whole right neighborhood of zero.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}
variable {S : Section D F γ}
namespace Side
variable (L : Side S)

theorem nonidentity (H : SourceField D F e) (hg : Entire D F γ) (S : Section D F γ) :
    ¬ (∀ᶠ r in 𝓝 S.u, S.P r = r) := by
  intro hi
  have hm : γ 0 ∈ interior (returning D F) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [S.meet H.domain H.analytic hg (mem_range_self 0) (S.returns.and hi)]
      with z hz
    obtain ⟨t,r,⟨hr,heq⟩,ht⟩ := hz
    refine transfer H.analytic (backwards ht) ⟨S.τ r,hr.2.1,?_⟩
    simpa only [heq] using hr.2.2.2.1
  rw [H.no_open_returns] at hm
  exact hm

theorem direction (H : SourceField D F e) (hg : Entire D F γ) :
    (∀ᶠ r in 𝓝 0, 0 < r → L.path r < r) ∨ (∀ᶠ r in 𝓝 0, 0 < r → r < L.path r) := by
  obtain ⟨hl,hr⟩ := S.alternative.resolve_left (nonidentity H hg S)
  rcases L.sign with hd | hd
  · have hpos (r : ℝ) (h : 0 < r) : L.coord r ∈ Ioi S.u := by
      rw [mem_Ioi,coord,hd]; linarith
    rcases hr with h | h
    · left
      filter_upwards [L.near.eventually (eventually_nhdsWithin_iff.mp h)] with r hh hp
      have hh' := hh (hpos r hp)
      rw [path,offset,hd]
      have he : L.coord r = S.u + r := by simp [coord,hd]
      linarith
    · right
      filter_upwards [L.near.eventually (eventually_nhdsWithin_iff.mp h)] with r hh hp
      have hh' := hh (hpos r hp)
      rw [path,offset,hd]
      have he : L.coord r = S.u + r := by simp [coord,hd]
      linarith
  · have hneg (r : ℝ) (h : 0 < r) : L.coord r ∈ Iio S.u := by
      rw [mem_Iio,coord,hd]; linarith
    rcases hl with h | h
    · right
      filter_upwards [L.near.eventually (eventually_nhdsWithin_iff.mp h)] with r hh hp
      have hh' := hh (hneg r hp)
      rw [path,offset,hd]
      have he : L.coord r = S.u - r := by simp [coord,hd,sub_eq_add_neg]
      linarith
    · left
      filter_upwards [L.near.eventually (eventually_nhdsWithin_iff.mp h)] with r hh hp
      have hh' := hh (hneg r hp)
      rw [path,offset,hd]
      have he : L.coord r = S.u - r := by simp [coord,hd,sub_eq_add_neg]
      linarith

theorem positive_path (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ) :
    ∀ᶠ r in 𝓝 0, 0 ≤ r → 0 ≤ L.path r := by
  filter_upwards [L.near.eventually (S.preserves_sides hF hg)] with r hh hp
  rcases hp.eq_or_lt with he | he
  · rw [← he,L.path_zero]
  rw [path,offset]
  rcases L.sign with hd | hd
  · rw [hd,one_mul]
    exact sub_nonneg.mpr (hh.2 (by rw [coord,hd]; linarith)).le
  · rw [hd,neg_one_mul]
    exact neg_nonneg.mpr (sub_nonpos.mpr (hh.1 (by rw [coord,hd]; linarith)).le)

theorem return_segment :
    ∀ᶠ r in 𝓝 0, Reaches D F (L.line r) (L.time r) (L.line (L.path r)) := by
  filter_upwards [L.near.eventually S.returns] with r hr
  simpa only [line,time,path,L.coord_offset] using hr.2.2.2.1

theorem continuous_path : ∀ᶠ r in 𝓝 0, ContinuousAt L.path r := by
  filter_upwards [L.near.eventually S.analytic.eventually_analyticAt] with r hr
  exact L.offset_continuous.continuousAt.comp (hr.continuousAt.comp
    (L.coord_continuous.continuousAt (x := r)))

theorem time_pos : 0 < L.time 0 := by
  rw [time,L.coord_zero]
  exact S.returns.self_of_nhds.2.1

theorem continuous_time : ContinuousAt L.time 0 := by
  have hh : ContinuousAt S.τ (L.coord 0) := by rw [L.coord_zero]; exact S.time.continuousAt
  exact hh.comp (L.coord_continuous.continuousAt (x := 0))

end Side
end CQL.PlanarChains
