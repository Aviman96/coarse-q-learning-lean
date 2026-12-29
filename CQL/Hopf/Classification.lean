module

public import CQL.Hopf.Maximum
import Mathlib.Tactic.Linarith

/-! # Local classification at the Hopf point, including the critical endpoint -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Hopf
open Real Set Filter Metric
open scoped Topology

theorem beta_lt_iff {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (beta s : ℝ) < (beta u : ℝ) ↔ s < u := by
  change 8+8*k*s^2 < 8+8*k*u^2 ↔ _
  rw [← sq_lt_sq₀ hs hu]
  unfold k
  constructor <;> intro h <;> linarith

variable {β : Sensitivity} {p q : ℝ → Pair} {P d δ : ℝ}

theorem Window.meets_tube (h : Window d δ) (hp : PeriodicOrbit β p) (hf : ∀ t, Fits d (p t))
    (hβ : (β:ℝ) ∈ Icc (8-δ) (8+δ)) : 8 < (β:ℝ) ∧ ∃ t, p t ∈ tube (scale β) := by
  obtain ⟨n,hn,u,hu,⟨t,ht⟩,hz⟩ := h.contact hp hf
  obtain ⟨ha,hb⟩ := h.test_bracket hn hu hβ hz
  have hc := (beta_above (div_pos hu.1 upper_pos)).trans ha
  have hs : 0 < scale β := sqrt_pos_of_pos
    (div_pos (sub_pos.mpr hc) (mul_pos (by norm_num) k_pos))
  have hl : scale β < u / lower :=
    (beta_lt_iff hs.le (div_pos hu.1 lower_pos).le).mp (by rwa [beta_scale hc.le])
  have hr : u / upper < scale β :=
    (beta_lt_iff (div_pos hu.1 upper_pos).le hs.le).mp (by rwa [beta_scale hc.le])
  have hm : u / scale β ∈ band := by
    constructor
    · exact (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact ((lt_div_iff₀ lower_pos).mp hl).le)
    · exact (div_le_iff₀ hs).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ upper_pos).mp hr).le)
  exact ⟨hc,t,n,hn,_,hm,by rw [ht,point_one,point_rescale (scale β),mul_div_cancel₀ _ hs.ne']⟩

/-- Local uniqueness concerns the image of the periodic trajectory, hence
is independent of the chosen time origin and choice of a period. -/
def UniqueAt (r : ℝ) (β : Sensitivity) (q : ℝ → Pair) : Prop :=
  range q ⊆ ball center r ∧ ∀ p, PeriodicOrbit β p → range p ⊆ ball center r → range p = range q

def NoCycle (r : ℝ) (β : Sensitivity) : Prop :=
  ∀ p, PeriodicOrbit β p → ¬range p ⊆ ball center r

theorem Window.no_cycle {r : ℝ} (h : Window d δ)
    (hf : ∀ z ∈ ball center r, Fits d z)
    (hb : (β:ℝ) ∈ Icc (8-δ) 8) : NoCycle r β := by
  intro p hp hr
  have hβ : (β:ℝ) ∈ Icc (8-δ) (8+δ) := ⟨hb.1,hb.2.trans (le_add_of_nonneg_right h.width.le)⟩
  exact hb.2.not_gt (h.meets_tube hp (fun t => hf _ (hr (mem_range_self t))) hβ).1

theorem Window.unique {r : ℝ} (h : Window d δ)
    (hf : ∀ z ∈ ball center r, Fits d z)
    (hb : (β:ℝ) ∈ Ioo 8 (8+δ)) (hs : Small (scale β)) (hprod : Produced β q P)
    (hc : Cycle β q P) (hr : range q ⊆ ball center r) : UniqueAt r β q := by
  obtain ⟨Y,T,hy,_,rfl,rfl⟩ := hprod
  refine ⟨hr,fun p hp hsub => ?_⟩
  have hβ : (β:ℝ) ∈ Icc (8-δ) (8+δ) := ⟨(sub_le_self _ h.width.le).trans hb.1.le,hb.2.le⟩
  obtain ⟨_,t,ht⟩ := h.meets_tube hp (fun t => hf _ (hsub (mem_range_self t))) hβ
  have hp' : PeriodicOrbit (beta (scale β)) p := by rwa [beta_scale hb.1.le]
  have hc' : Cycle (beta (scale β)) (path (scale β) Y T) (T turn) := by
    rw [beta_scale hb.1.le]
    exact hc
  exact hs.identify hy hc' hp' ht

theorem AboveEight.and {P Q : Sensitivity → Prop} (hp : AboveEight P) (hq : AboveEight Q) :
    AboveEight (fun β => P β ∧ Q β) := by
  obtain ⟨a,ha,h₁⟩ := hp
  obtain ⟨b,hb,h₂⟩ := hq
  exact ⟨min a b,lt_min ha hb,fun β hβ =>
    ⟨h₁ β ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩,
      h₂ β ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_right _ _) _)⟩⟩⟩

/-- The same ball works to the left, at the threshold, and to the right.
The right-hand uniqueness is among *all* nonconstant periodic trajectories
whose images lie in this ball. -/
def LocalClassification : Prop :=
  ∃ r > (0:ℝ), ball center r ⊆ square ∧ ∃ δ > (0:ℝ),
    (∀ β : Sensitivity, (β:ℝ) ∈ Ioo (8-δ) 8 → NoCycle r β) ∧
    (∀ β : Sensitivity, (β:ℝ) = 8 → NoCycle r β) ∧
    ∀ β : Sensitivity, (β:ℝ) ∈ Ioo 8 (8+δ) →
      ∃ q P, Produced β q P ∧ AttractingCycle β q P ∧ UniqueAt r β q

theorem local_classification : LocalClassification := by
  obtain ⟨d,η,h⟩ := window_exists
  obtain ⟨r,hr,hin,hf⟩ := h.uniform_ball
  obtain ⟨a,ha,H⟩ := produced_cycles.and ((scale_above eventually_small).and
    (produced_asymptotics hr))
  let δ := min η a
  have hδ : 0 < δ := lt_min h.width ha
  refine ⟨r,hr,hin,δ,hδ,fun β hβ => h.no_cycle hf ?_,fun β hβ => h.no_cycle hf ?_,?_⟩
  · exact ⟨(sub_le_sub_left (min_le_left η a) _).trans hβ.1.le,hβ.2.le⟩
  · rw [hβ]
    exact ⟨sub_le_self _ h.width.le,le_rfl⟩
  intro β hβ
  have hv : (β:ℝ) ∈ Ioo 8 (8+η) := ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_left η a) 8)⟩
  obtain ⟨⟨q,P,hq,hc⟩,hs,hh⟩ := H β ⟨hβ.1,hβ.2.trans_le (add_le_add_right (min_le_right η a) 8)⟩
  refine ⟨q,P,hq,hc,h.unique hf hv hs hq hc.cycle ?_⟩
  rintro _ ⟨t,rfl⟩
  exact ((hh _ _ hq).2 t).1

end CQL.Cycling.Hopf
