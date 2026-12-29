module

public import CQL.Degree.Pasting

/-!
# Stability under approximation at a zero-free collar
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Filter Metric
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι]

def Close (F H : Space ι → Space ι) (p : Space ι) (r ε : ℝ) : Prop :=
  ∀ x ∈ closedBall p r, ‖F x - H x‖ < ε

def Free (H : Space ι → Space ι) (p : Space ι) (a r : ℝ) : Prop :=
  ∀ x, a ≤ dist x p → dist x p ≤ r → H x ≠ 0

def Alone (H : Space ι → Space ι) (p : Space ι) (r : ℝ) : Prop :=
  ∀ x ∈ closedBall p r, H x = 0 → x = p

variable {F G H : Space ι → Space ι} {p : Space ι} {r a : ℝ}

theorem Alone.free (h : Alone H p r) (ha : 0 < a) : Free H p a r := by
  intro x hx hr hx'
  rw [h x hr hx',dist_self] at hx
  exact ha.not_ge hx

theorem min_norm {s : Set (Space ι)} (hc : Continuous H) (hk : IsCompact s)
    (hn : ∀ x ∈ s, H x ≠ 0) : ∃ ε > 0, ∀ x ∈ s, ε ≤ ‖H x‖ := by
  rcases s.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn h hc.norm.continuousOn
  exact ⟨‖H x‖,norm_pos_iff.mpr (hn x hx),fun _ h => hm h⟩

theorem Free.separation (h : Free H p a r) (hc : Continuous H) :
    ∃ ε > 0, ∀ x, a ≤ dist x p → dist x p ≤ r → ε ≤ ‖H x‖ := by
  obtain ⟨ε,hε,he⟩ := min_norm hc
    ((isCompact_closedBall p r).diff isOpen_ball)
    (fun x hx => h x (not_lt.mp hx.2) hx.1)
  exact ⟨ε,hε,fun x hx hr => he x ⟨hr,not_lt.mpr hx⟩⟩

theorem tally_smaller (h : Free F p a r) (ha : a ≤ r) :
    tally F (ball p a) = tally F (ball p r) := by
  unfold tally
  congr 1
  funext x
  by_cases hx : dist x p < a
  · have hi : x ∈ ball p a := hx
    have hj : x ∈ ball p r := hx.trans_le ha
    by_cases hz : x ∈ zeros F
    · unfold marker
      rw [ite_eq_left ⟨hz,hi⟩,ite_eq_left ⟨hz,hj⟩]
    · simp [marker,hz]
  by_cases hy : dist x p < r
  · have hn := h x (not_lt.mp hx) hy.le
    simp [marker,zeros,hn]
  simp [marker,mem_ball,hx,hy]

theorem collar (hc : Continuous H) (ha : Alone H p r) (hr : 0 < r) :
    ∃ ε > 0, ∀ {F G}, Good F → Good G → Close F H p r ε → Close G H p r ε →
      tally F (ball p r) = tally G (ball p r) := by
  obtain ⟨ε,hε,he⟩ := (ha.free (half_pos hr)).separation hc
  refine ⟨ε/3,by positivity,?_⟩
  intro F G hF hG hf hg
  refine paste_eq hF hG hr ?_ ?_
  · intro x hl hu hx
    have hz := hf x hu
    rw [hx,zero_sub,norm_neg] at hz
    linarith [he x hl hu]
  · intro x hl hu
    have ht := norm_sub_le (F x - H x) (G x - H x)
    rw [sub_sub_sub_cancel_right] at ht
    have hh := norm_sub_le (G x) (G x - H x)
    rw [sub_sub_cancel] at hh
    linarith [hf x hu,hg x hu,he x hl hu]

end CQL.Degree
