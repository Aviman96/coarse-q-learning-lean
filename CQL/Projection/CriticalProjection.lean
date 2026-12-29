module

public import CQL.Projection.RegularBound
public import CQL.Projection.Penalty
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Set.Finite.Basic

/-!
# A one-coordinate projection test

If the projection contains no interval, each finite sample of its
values supplies a distinct regular critical point for one common
tilted penalty. The uniform regular-root bound forces finiteness.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Filter Function Set
open scoped Topology ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : List ι} {f : Space ι → ℝ}

def gradient (f : Space ι → ℝ) (x : Space ι) : Space ι := fun i => part f i x

theorem gradient_tilt {b x : Space ι} (h : ContDiff ℝ ∞ f)
    (hx : IsLocalMin (tilt f b) x) : gradient f x = b := by
  let L : Space ι →L[ℝ] ℝ := ∑ j, b j • (ContinuousLinearMap.proj j : Space ι →L[ℝ] ℝ)
  have he (z : Space ι) : L z = ∑ j, b j * z j := by
    simp [L]
  have hs : tilt f b = fun z => f z - L z := by
    funext z
    rw [tilt,he]
  rw [hs] at hx
  have hd := hx.hasFDerivAt_eq_zero
    (((h.differentiable (by simp) x).hasFDerivAt).sub (L.hasFDerivAt))
  have hl := sub_eq_zero.mp hd
  funext i
  rw [gradient,part,hl,he]
  simp [axis,Pi.single_apply]

def stationary (f : Space ι → ℝ) (p : ℝ × Space ι) (x : Space ι) :=
  gradient (penalized f p.1) x - p.2

omit [DecidableEq ι] in
theorem penalized_family (hf : Family e (fun _ : Unit => f)) :
    Family e (fun p : ℝ × Space ι => penalized f p.1) :=
  (((hf.param (fun _ : ℝ × Space ι => ())).pow 2).add ((Family.coeff (Prod.fst : ℝ × Space ι → ℝ)).mul Family.squares))

theorem stationary_system (hf : Family e (fun _ : Unit => f)) :
    System e (stationary f) :=
  fun i => ((penalized_family hf).partial i).sub (Family.coeff fun p : ℝ × Space ι => p.2 i)

theorem critical_dense (hf : Family e (fun _ : Unit => f)) (t : ℝ) :
    Dense {b : Space ι | ∀ x, IsLocalMin (tilt (penalized f t) b) x →
      stationary f (t,b) x = 0 ∧ jac (stationary f (t,b)) x ≠ 0} := by
  let g := gradient (penalized f t)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_pi.mpr fun i => ((penalized_family hf).partial i).smooth (t,0)
  apply (regular_dense hg).mono
  intro b hb x hx
  have he : g x = b := gradient_tilt ((penalized_family hf).smooth (t,0)) hx
  refine ⟨sub_eq_zero.mpr he,?_⟩
  have hd : fderiv ℝ (stationary f (t,b)) x = fderiv ℝ g x :=
    ((hg.differentiable (by simp) x).hasFDerivAt.sub_const b).fderiv
  unfold jac
  rw [hd]
  exact hb x he

omit [DecidableEq ι] in
theorem finite_shadow (hf : Family e (fun _ : Unit => f)) (i : ι)
    (h : NoInterval (shadow i f)) : (shadow i f).Finite := by
  classical
  obtain ⟨N,hN⟩ := (stationary_system hf).uniform
  by_contra hn
  obtain ⟨s,hs,hc⟩ := (show (shadow i f).Infinite from hn).exists_subset_card_eq (N+1)
  obtain ⟨U,hu,hd⟩ := s.finite_toSet.t2_separation
  have hh (j : ↥s) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ b : Space ι in 𝓝 0,
        ∃ y, y i ∈ U j.val ∧ IsLocalMin (tilt (penalized f t) b) y := by
    obtain ⟨x,he,hx⟩ := hs j.property
    apply projected_minimum (hf.smooth ()).continuous hx h
    rw [he]
    exact (hu j).2.mem_nhds (hu j).1
  obtain ⟨t,ht⟩ := (eventually_all.mpr hh).exists
  obtain ⟨W,hw,ho,h0⟩ := _root_.mem_nhds_iff.mp (eventually_all.mpr ht)
  obtain ⟨b,hb,hb'⟩ := (critical_dense hf t).exists_mem_open ho ⟨0,h0⟩
  have hp : ∀ j : ↥s, ∃ y, y i ∈ U j.val ∧ IsLocalMin (tilt (penalized f t) b) y :=
    hw hb'
  choose y hy hm using hp
  have hi : Injective y := by
    intro j k h'
    by_contra hne
    exact Set.disjoint_left.mp (hd j.property k.property (fun e => hne (Subtype.ext e)))
      (hy j) (h'.symm ▸ hy k)
  have he := (hN (t,b)).le_card hi fun j => hb (y j) (hm j)
  rw [Fintype.card_coe,hc] at he
  exact Nat.not_succ_le_self _ he

omit [DecidableEq ι] in
theorem projection_test (hf : Family e (fun _ : Unit => f)) (i : ι) :
    (shadow i f).Finite ∨ ∃ l r, l < r ∧ Ioo l r ⊆ shadow i f := by
  by_cases h : NoInterval (shadow i f)
  · exact .inl (finite_shadow hf i h)
  · right
    unfold NoInterval at h
    push Not at h
    exact h

end CQL.Projection
