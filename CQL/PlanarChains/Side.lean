module

public import CQL.PlanarChains.Cycle

/-!
# Invariant sides of a regular periodic orbit

Each of the two transverse half intervals carries its own label.
The corresponding open set in the complement is preserved along
positive and negative solution segments. We do not need to identify
its connected components.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

def region (S : Section D F γ) (p : ℂ) : Set Plane :=
  {z | z ∉ range γ ∧ label γ S.φ S.a S.c z = p}

structure Side (S : Section D F γ) where
  d : ℝ
  sign : d = 1 ∨ d = -1
  p : ℂ
  tests : ∀ᶠ t in 𝓝 S.u, S.line t ∈ region S p ↔ 0 < d * (t-S.u)

variable {S : Section D F γ}

namespace Side
variable (L : Side S)

def coord (r : ℝ) : ℝ := S.u + L.d*r
def line (r : ℝ) : Plane := S.line (L.coord r)
def offset (s : ℝ) : ℝ := L.d*(s-S.u)
def path (r : ℝ) : ℝ := L.offset (S.P (L.coord r))
def time (r : ℝ) : ℝ := S.τ (L.coord r)

theorem coord_zero : L.coord 0 = S.u := by simp [coord]
theorem line_zero : L.line 0 = γ 0 := by rw [line,L.coord_zero,S.cut.base]
theorem path_zero : L.path 0 = 0 := by rw [path,L.coord_zero,S.fixed]; simp [offset]
theorem offset_coord (r : ℝ) : L.offset (L.coord r) = r := by
  unfold offset coord
  rcases L.sign with h | h <;> rw [h] <;> ring
theorem coord_offset (s : ℝ) : L.coord (L.offset s) = s := by
  unfold offset coord
  rcases L.sign with h | h <;> rw [h] <;> ring

theorem coord_continuous : Continuous L.coord := by unfold coord; fun_prop
theorem line_continuous : Continuous L.line := S.cut.line.comp L.coord_continuous
theorem offset_continuous : Continuous L.offset := by unfold offset; fun_prop

theorem near : Tendsto L.coord (𝓝 0) (𝓝 S.u) := by
  simpa only [L.coord_zero] using L.coord_continuous.tendsto 0

theorem closed_off (hx : x ∉ range γ) (hn : x ∉ region S L.p) :
    ∀ᶠ y in 𝓝 x, y ∉ region S L.p := by
  filter_upwards [S.cut.toLoop.locally hx] with y hy
  exact fun h => hn ⟨hx,hy.2.symm.trans h.2⟩

theorem isOpen_region : IsOpen (region S L.p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  filter_upwards [S.cut.toLoop.locally hz.1] with y hy
  exact ⟨hy.1,hy.2.trans hz.2⟩

theorem stays (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ)
    (hr : Reaches D F x t y) (hx : x ∈ region S L.p) : y ∈ region S L.p :=
  ⟨mt (hg.same_orbit hF hr).mpr hx.1,
    (S.cut.toLoop.conserved hF hg hr hx.1).symm.trans hx.2⟩

end Side

theorem both_sides (S : Section D F γ) :
    ∃ L R : Side S, ∀ᶠ t in 𝓝 S.u, t ≠ S.u →
      S.line t ∈ region S L.p ∨ S.line t ∈ region S R.p := by
  obtain ⟨p,q,hne,hs⟩ := S.cut.separation
  have hl : ∀ᶠ t in 𝓝 S.u, S.line t ∈ region S p ↔ 0 < -1 * (t-S.u) := by
    filter_upwards [hs] with t ht
    constructor
    · intro h
      rcases lt_trichotomy t S.u with hh | hh | hh
      · linarith
      · exact (h.1 ⟨0,by rw [hh,S.cut.base]⟩).elim
      exact (hne (h.2.symm.trans (ht.2.2 hh))).elim
    · intro h
      have hh : t < S.u := by linarith
      exact ⟨ht.1 hh.ne,ht.2.1 hh⟩
  have hr : ∀ᶠ t in 𝓝 S.u, S.line t ∈ region S q ↔ 0 < 1 * (t-S.u) := by
    filter_upwards [hs] with t ht
    constructor
    · intro h
      rcases lt_trichotomy t S.u with hh | hh | hh
      · exact (hne ((ht.2.1 hh).symm.trans h.2)).elim
      · exact (h.1 ⟨0,by rw [hh,S.cut.base]⟩).elim
      linarith
    · intro h
      have hh : S.u < t := by linarith
      exact ⟨ht.1 hh.ne',ht.2.2 hh⟩
  refine ⟨⟨-1,Or.inr rfl,p,hl⟩,⟨1,Or.inl rfl,q,hr⟩,?_⟩
  filter_upwards [hs] with t ht h
  rcases h.lt_or_gt with he | he
  · exact Or.inl ⟨ht.1 h,ht.2.1 he⟩
  · exact Or.inr ⟨ht.1 h,ht.2.2 he⟩

end CQL.PlanarChains
