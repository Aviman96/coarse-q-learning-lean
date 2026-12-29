module

public import CQL.Degree.LocalIndex

/-!
# Local degree on isolated zeros

Independence of the isolating radius and of the small regular target.
The extension at points outside the stated domain carries no assertion.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Filter Metric
open scoped ContDiff Topology Classical
variable {ι : Type*} [Fintype ι]

def HasIndex (H : Space ι → Space ι) (p : Space ι) (d : ℤ) : Prop :=
  ∃ r > 0, Alone H p r ∧ Certificate H p r d

def index (H : Space ι → Space ι) (p : Space ι) :=
  if h : ∃ d, HasIndex H p d then h.choose else (0 : ℤ)

variable {H : Space ι → Space ι} {p : Space ι} {d e : ℤ} {r : ℝ}

theorem HasIndex.unique (h : HasIndex H p d) (k : HasIndex H p e)
    (s : Admissible H) : d = e := by
  obtain ⟨r,hr,ha,hc⟩ := h
  obtain ⟨a,hb,hh,hd⟩ := k
  rcases le_total a r with hu|hu
  · exact hc.agree hd s ha hb hu
  · exact (hd.agree hc s hh hr hu).symm

theorem HasIndex.eq (h : HasIndex H p d) (s : Admissible H) : index H p = d := by
  have he : ∃ e, HasIndex H p e := ⟨d,h⟩
  unfold index
  split
  next ha => exact ha.choose_spec.unique h s
  next hn => exact (hn he).elim

theorem index_certificate (s : Admissible H) (hr : 0 < r) (ha : Alone H p r) :
    Certificate H p r (index H p) := by
  obtain ⟨d,h⟩ := certificate_exists s hr ha
  have he : HasIndex H p d := ⟨r,hr,ha,h⟩
  rwa [he.eq s]

theorem regular_targets (s : Admissible H) (hr : 0 < r) (ha : Alone H p r) :
    ∃ ε > 0, (∀ b, ‖b‖ < ε → (∀ x, H x = b → jac H x ≠ 0) →
      tally (shifted H b) (ball p r) = index H p) ∧
      ∀ δ > 0, ∃ b, ‖b‖ < min ε δ ∧ (∀ x, H x = b → jac H x ≠ 0) := by
  obtain ⟨ε,hε,h⟩ := index_certificate s hr ha
  refine ⟨ε,hε,fun b hb hg => h (s.good hg) (close_shifted H p r hb),?_⟩
  intro δ hδ
  obtain ⟨b,hb,hb'⟩ := Metric.mem_closure_iff.mp
    (Projection.regular_dense s.smooth (0 : Space ι)) (min ε δ) (lt_min hε hδ)
  rw [dist_zero_left] at hb'
  exact ⟨b,hb',hb⟩

theorem isolated_ball (hf : (zeros H).Finite) (p : Space ι) :
    ∃ r > 0, Alone H p r := by
  have h : (zeros H \ {p})ᶜ ∈ 𝓝 p :=
    (show (zeros H \ {p}).Finite from hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp h
  refine ⟨r,hr,fun x hx hh => ?_⟩
  by_contra hn
  exact he hx ⟨hh,hn⟩

theorem Alone.mono (h : Alone H p r) {a : ℝ} (ha : a ≤ r) : Alone H p a :=
  fun x hx => h x (closedBall_subset_closedBall ha hx)

theorem index_small (s : Admissible H) (hf : (zeros H).Finite) (p : Space ι) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Alone H p r ∧ Certificate H p r (index H p) := by
  obtain ⟨r,hr,ha⟩ := isolated_ball hf p
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with a h₁ h₂
  have h₃ : a < r := h₂
  exact ⟨ha.mono h₃.le,index_certificate s h₁ (ha.mono h₃.le)⟩

end CQL.Degree
