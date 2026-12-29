module

public import CQL.OrbitWelfare.Enclosure
public import CQL.OrbitWelfare.Gap
import Mathlib.Tactic.Linarith

/-!
# Repeated crossings along the selected orbit and on the recorded path

The same times witness strict comparisons for the observed affine score
and the actual average. Continuous interpolation is needed only for the
equalities on the limiting orbit.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Cycling.Robust.Record

variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {c : ℝ}

theorem continuous_score (θ : Θ) : Continuous (score θ) := by
  unfold score
  fun_prop

def Crosses (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ s, ∃ l p h q r : ℝ, s < l ∧ l < p ∧ p < h ∧ h < q ∧ q < r ∧
    f l < c ∧ f p = c ∧ c < f h ∧ f q = c ∧ f r < c

theorem crosses {f : ℝ → ℝ} {T : ℝ} (hc : Continuous f) (ht : 0 < T)
    (hp : Function.Periodic f T) {x y : ℝ} (hx : f x < c) (hy : c < f y) :
    Crosses f c := by
  have later (a t : ℝ) : ∃ b, a < b ∧ f b = f t := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((a-t)/T)
    exact ⟨t + n*T, by linarith only [(div_lt_iff₀ ht).mp hn], hp.nat_mul n t⟩
  intro s
  obtain ⟨l,hsl,hl⟩ := later s x
  obtain ⟨h,hlh,hh⟩ := later l y
  obtain ⟨r,hhr,hr⟩ := later h x
  have h₁ := hl.trans_lt hx
  have h₂ := hy.trans_eq hh.symm
  have h₃ := hr.trans_lt hx
  obtain ⟨p,hp',he⟩ := intermediate_value_Icc hlh.le hc.continuousOn ⟨h₁.le,h₂.le⟩
  obtain ⟨q,hq,hf⟩ := intermediate_value_Icc' hhr.le hc.continuousOn ⟨h₃.le,h₂.le⟩
  exact ⟨l,p,h,q,r,hsl,hp'.1.lt_of_ne (fun h => h₁.ne (congrArg f h |>.trans he)),
    hp'.2.lt_of_ne (fun h => h₂.ne (he.symm.trans (congrArg f h))),
    hq.1.lt_of_ne (fun h => h₂.ne' (congrArg f h |>.trans hf)),
    hq.2.lt_of_ne (fun h => h₃.ne' (hf.symm.trans (congrArg f h))),
    h₁,he,h₂,hf,h₃⟩

theorem curve (h : PeriodicLimit θ β K)
    {u v : ℝ} (hi : score θ '' (actual θ '' (θ.project '' K)) = Icc u v)
    (hl : u < c) (hh : c < v) :
    ∃ (γ : ℝ → Joint) (T : ℝ), 0 < T ∧ IsJointTrajectoryOn θ.tree β γ univ ∧
      Function.Periodic γ T ∧ (∃ t s, γ t ≠ γ s) ∧ range γ = K ∧
      Crosses (score θ ∘ actual θ ∘ θ.project ∘ γ) c := by
  obtain ⟨γ,T,hT,hd,hper,hn,rfl⟩ := h
  have hc : Continuous γ := continuousOn_univ.mp hd.2.continuousOn
  have hu : u ∈ score θ '' (actual θ '' (θ.project '' range γ)) :=
    hi.symm ▸ left_mem_Icc.mpr (hl.trans hh).le
  have hv : v ∈ score θ '' (actual θ '' (θ.project '' range γ)) :=
    hi.symm ▸ right_mem_Icc.mpr (hl.trans hh).le
  obtain ⟨_,⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩,hx⟩ := hu
  obtain ⟨_,⟨_,⟨_,⟨y,rfl⟩,rfl⟩,rfl⟩,hy⟩ := hv
  have ha : Continuous (actual θ) := (chart θ).continuous
  exact ⟨γ,T,hT,hd,hper,hn,rfl,crosses (x := x) (y := y)
    ((continuous_score θ).comp (ha.comp (θ.continuous_project.comp hc))) hT
    (fun t => by simp only [Function.comp_apply,hper t]) (hx.trans_lt hl) (hh.trans_eq hy.symm)⟩

def Alternates (u v : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ N, ∃ l h r : ℕ, N < l ∧ l < h ∧ h < r ∧ u l < c ∧ v l < c ∧
    c < u h ∧ c < v h ∧ u r < c ∧ v r < c

variable {S : Type*} [Fintype S] [DecidableEq S]
  {U : ReducedTree S} {e : S ≃ Classes}
  {y : ℕ → Valuation S × Valuation S} {u : ℕ → ℝ} {b : ℕ → ℝ × ℝ}

theorem score_image (rel : TableRelabel U θ.tree e)
    (hy : WelfareAccumulation U β y u) :
    score θ '' (actual θ '' (θ.project '' (TableRelabel.state e '' subsequentialLimits y))) =
      Icc (liminf u atTop) (limsup u atTop) := by
  have hk := rel.compact_orbits
    (HasCompactJointOrbits.of_invariant hy.compact hy.subset_domain hy.invariant)
  rw [← hy.interval,← TableRelabel.welfare_image e (subsequentialLimits y),image_image,image_image]
  exact Set.image_congr fun p hp => (θ.welfare_eq hk hp).symm

theorem concurrent (rel : TableRelabel U θ.tree e)
    (hy : WelfareAccumulation U β y u)
    (ht : Tendsto (fun n => b n - actual θ (θ.project (TableRelabel.state e (y n))))
      atTop (𝓝 0)) {a : ℝ} (ha : a ∈ welfareStatistic '' subsequentialLimits y) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 a) ∧
      Tendsto (score θ ∘ b ∘ j) atTop (𝓝 a) := by
  have hk := rel.compact_orbits
    (HasCompactJointOrbits.of_invariant hy.compact hy.subset_domain hy.invariant)
  obtain ⟨p,hp,rfl⟩ := ha
  have he : score θ (actual θ (θ.project (TableRelabel.state e p))) = welfareStatistic p :=
    (θ.welfare_eq hk (mem_image_of_mem _ hp)).symm.trans (TableRelabel.statistic_eq _ _)
  obtain ⟨j,hj,hz⟩ := hp
  refine ⟨j,hj,?_,?_⟩
  · simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (hy.difference.comp hj.tendsto_atTop).add ((continuous_welfareStatistic.tendsto p).comp hz)
  · have hc : Continuous (actual θ ∘ θ.project ∘ TableRelabel.state e) :=
      (chart θ).continuous.comp (θ.continuous_project.comp (TableRelabel.state_continuous e))
    have hb : Tendsto (b ∘ j) atTop (𝓝 (actual θ (θ.project (TableRelabel.state e p)))) := by
      simpa only [Function.comp_def,sub_add_cancel,zero_add] using
        (ht.comp hj.tendsto_atTop).add ((hc.tendsto p).comp hz)
    rw [← he]
    exact ((continuous_score θ).tendsto _).comp hb

theorem alternation (rel : TableRelabel U θ.tree e)
    (hy : WelfareAccumulation U β y u)
    (ht : Tendsto (fun n => b n - actual θ (θ.project (TableRelabel.state e (y n))))
      atTop (𝓝 0)) (hl : liminf u atTop < c) (hh : c < limsup u atTop) :
    Alternates u (score θ ∘ b) c := by
  obtain ⟨j,hj,h₁,h₂⟩ := concurrent rel hy ht hy.minimum.1
  obtain ⟨i,hi,h₃,h₄⟩ := concurrent rel hy ht hy.maximum.1
  have low (N : ℕ) : ∃ n, N < n ∧ u n < c ∧ score θ (b n) < c := by
    obtain ⟨n,hn⟩ := ((hj.tendsto_atTop.eventually (eventually_gt_atTop N)).and
      ((h₁.eventually_lt_const hl).and (h₂.eventually_lt_const hl))).exists
    exact ⟨j n,hn⟩
  intro N
  obtain ⟨l,hl',hl₁,hl₂⟩ := low N
  obtain ⟨n,hn,h₁',h₂'⟩ := ((hi.tendsto_atTop.eventually (eventually_gt_atTop l)).and
    ((h₃.eventually_const_lt hh).and (h₄.eventually_const_lt hh))).exists
  obtain ⟨r,hr,hr'⟩ := low (i n)
  exact ⟨l,i n,r,hl',hn,hr,hl₁,hl₂,h₁',h₂',hr'⟩

end CQL.Cycling.Robust.Record
