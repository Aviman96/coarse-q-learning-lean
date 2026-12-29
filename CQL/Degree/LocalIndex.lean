module

public import CQL.Degree.Collar
public import CQL.Projection.SardBoundary

/-!
# Index certificates at a small isolating ball

An admissible map is a smooth bounded displacement of the identity.
Regular constant perturbations exist arbitrarily close to zero. A
certificate determines the integer on all sufficiently close regular
approximations of this kind and even on nonconstant perturbations.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open CQL.Orientation Set Filter Metric
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι]

structure Admissible (H : Space ι → Space ι) : Prop where
  smooth : ContDiff ℝ ∞ H
  bound : ∃ B, ∀ x, ‖x - H x‖ ≤ B

def shifted (H : Space ι → Space ι) (b x : Space ι) := H x - b

def Certificate (H : Space ι → Space ι) (p : Space ι) (r : ℝ) (d : ℤ) : Prop :=
  ∃ ε > 0, ∀ {F}, Good F → Close F H p r ε → tally F (ball p r) = d

variable {F H : Space ι → Space ι} {p b : Space ι} {d e : ℤ} {r a ε : ℝ}

theorem jac_shifted (H : Space ι → Space ι) (b x : Space ι) :
    jac (shifted H b) x = jac H x := by
  unfold jac shifted
  rw [fderiv_sub_const (𝕜 := ℝ) (f := H) b]

theorem Admissible.good (h : Admissible H) (hb : ∀ x, H x = b → jac H x ≠ 0) :
    Good (shifted H b) := by
  refine ⟨h.smooth.sub contDiff_const,?_,fun x hx => ?_⟩
  · obtain ⟨B,hB⟩ := h.bound
    refine ⟨B + ‖b‖,fun x => ?_⟩
    rw [shifted,show x - (H x - b) = x - H x + b by abel]
    exact (norm_add_le _ _).trans (add_le_add (hB x) le_rfl)
  rw [jac_shifted]
  exact hb x (sub_eq_zero.mp hx)

theorem Admissible.regular (h : Admissible H) (hε : 0 < ε) :
    ∃ b, ‖b‖ < ε ∧ Good (shifted H b) := by
  obtain ⟨b,hb,hb'⟩ := Metric.mem_closure_iff.mp
    (Projection.regular_dense h.smooth (0 : Space ι)) ε hε
  rw [dist_zero_left] at hb'
  exact ⟨b,hb',h.good hb⟩

theorem close_shifted (H : Space ι → Space ι) (p : Space ι) (r : ℝ)
    (hb : ‖b‖ < ε) : Close (shifted H b) H p r ε := by
  intro x _
  rw [shifted,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact hb

theorem certificate_exists (h : Admissible H) (hr : 0 < r) (ha : Alone H p r) :
    ∃ d, Certificate H p r d := by
  obtain ⟨ε,hε,he⟩ := collar h.smooth.continuous ha hr
  obtain ⟨b,hb,hg⟩ := h.regular hε
  exact ⟨tally (shifted H b) (ball p r),ε,hε,fun hF hs =>
    he hF hg hs (close_shifted H p r hb)⟩

theorem Certificate.unique (h : Certificate H p r d) (k : Certificate H p r e)
    (s : Admissible H) : d = e := by
  obtain ⟨ε,hε,he⟩ := h
  obtain ⟨δ,hδ,hd⟩ := k
  obtain ⟨b,hb,hg⟩ := s.regular (lt_min hε hδ)
  exact (he hg (close_shifted H p r (lt_min_iff.mp hb).1)).symm.trans
    (hd hg (close_shifted H p r (lt_min_iff.mp hb).2))

theorem Certificate.agree (h : Certificate H p r d) (k : Certificate H p a e)
    (s : Admissible H) (hh : Alone H p r) (ha : 0 < a) (har : a ≤ r) : d = e := by
  obtain ⟨ε,hε,he⟩ := h
  obtain ⟨δ,hδ,hd⟩ := k
  obtain ⟨η,hη,ht⟩ := (hh.free ha).separation s.smooth.continuous
  obtain ⟨b,hb,hg⟩ := s.regular (lt_min (lt_min hε hδ) hη)
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨hbe,hbd⟩ := lt_min_iff.mp hb₁
  rw [← he hg (close_shifted H p r hbe),← hd hg (close_shifted H p a hbd)]
  refine (tally_smaller ?_ har).symm
  intro x hx hr hx'
  rw [← sub_eq_zero.mp hx'] at hb₂
  exact hb₂.not_ge (ht x hx hr)

end CQL.Degree
