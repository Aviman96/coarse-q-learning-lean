module

public import CQL.Examples.IntermediatePerturbation
import Mathlib.Topology.Order.Lattice

/-!
# Strict ordered-pair covariance in one open parameter neighborhood

All extrema are over fixed finite sets. Perturbing the two primitive
bounds first gives a neighborhood uniform in both the valuation and the
finite sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.IntermediateSingleton
open Filter Set
open scoped Topology

section

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem mass0_cont (u : Menu H) :
    Continuous (fun p : Parameters H => mass0 (atTable p) u.val) := by
  have he : (fun p : Parameters H => mass0 (atTable p) u.val) =
      fun p => p.mass u := funext fun p => mass0_of_mem (atTable p) u.property
  rw [he]
  exact mass_cont u

theorem lower_cont (s : S) (hs : {s} ∈ H.menus) :
    Continuous (fun p : Parameters H => primitiveLowerBound (atTable p) s) := by
  have ha : Continuous (fun p : Parameters H => availability (atTable p) s) := by
    change Continuous (fun p : Parameters H => ∑ u ∈ menusFor H s, p.mass u)
    apply continuous_finsetSum
    intro u _
    exact mass_cont u
  have hm : Continuous (fun p : Parameters H => payoffMin (atTable p) s) :=
    Continuous.finset_inf'_apply (f := fun u : Menu H => fun p : Parameters H =>
      payoff0 (atTable p) u.val s) (menusFor_nonempty H s) (fun u _ => payoff_cont u s)
  have he : Continuous (fun p : Parameters H => mass0 (atTable p) {s}) :=
    mass0_cont (H := H) ⟨{s},hs⟩
  have hy : Continuous (fun p : Parameters H => payoff0 (atTable p) {s} s) :=
    payoff_cont (H := H) ⟨{s},hs⟩ s
  exact hm.add ((he.div ha (fun p => (availability_pos (atTable p) s).ne')).mul (hy.sub hm))

theorem upper_cont (p₀ : Parameters H) (s r : S)
    (h : (pairMenus (atTable p₀) s r).Nonempty) (hb : {s,r} ∈ H.menus) :
    Continuous (fun p : Parameters H =>
      primitiveUpperBound (atTable p) s r h) := by
  have ha : Continuous (fun p : Parameters H => higherPairMass (atTable p) s r) := by
    change Continuous (fun p : Parameters H =>
      ∑ u ∈ (pairMenus (atTable p₀) s r).filter (fun u => ({s,r} : Finset S) ⊂ u.val), p.mass u)
    apply continuous_finsetSum
    intro u _
    exact mass_cont u
  have hm : Continuous (fun p : Parameters H =>
      (pairMenus (atTable p₀) s r).sup' h fun u => payoff0 (atTable p) u.val s) :=
    Continuous.finset_sup'_apply (f := fun u : Menu H => fun p : Parameters H =>
      payoff0 (atTable p) u.val s) h (fun u _ => payoff_cont u s)
  have he : Continuous (fun p : Parameters H => mass0 (atTable p) {s,r}) :=
    mass0_cont (H := H) ⟨{s,r},hb⟩
  have hy : Continuous (fun p : Parameters H => payoff0 (atTable p) {s,r} s) :=
    payoff_cont (H := H) ⟨{s,r},hb⟩ s
  exact ((he.mul hy).add (ha.mul hm)).div (he.add ha)
    (fun p => (pairMass_pos (atTable p) s r (hb)).ne')

end

theorem strict_near :
    ∀ᶠ p in 𝓝 (tree.parameters : Parameters support),
      ∀ (β : Sensitivity) (v : Valuation (Fin 3)) (s r : Fin 3), s ≠ r →
        payoffCrowdingCovariance (atTable p) β v s r < 0 := by
  have hf : ∀ᶠ p in 𝓝 (tree.parameters : Parameters support),
      ∀ s r, s ≠ r → primitiveUpperBound (atTable p) s r (cooccurring s r) <
        primitiveLowerBound (atTable p) s := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun r => ?_
    by_cases h : s = r
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hc : primitiveUpperBound tree s r (cooccurring s r) < primitiveLowerBound tree s := by
      rw [upperBound_eq h,lowerBound_eq]
      norm_num
    filter_upwards [(isOpen_lt (upper_cont (H := support) tree.parameters s r
      (cooccurring s r) (binary_supported s r)) (lower_cont (H := support) s (singleton_supported s))).mem_nhds
      (x := (tree.parameters : Parameters support)) hc] with p hp _
    exact hp
  filter_upwards [hf] with p hp β v s r h
  let T := atTable p
  have hu := displacedMean_le_primitiveUpperBound T β v s r (cooccurring s r) (binary_supported s r)
  have hl := primitiveLowerBound_le_assessment T β v s (singleton_supported s)
  rw [payoffCrowdingCovariance_eq T β v s r (cooccurring s r)]
  exact mul_neg_of_pos_of_neg (rivalExpectation_pos T β v s r (cooccurring s r))
    (sub_neg.mpr ((hu.trans_lt (hp s r h)).trans_le hl))

end CQL.IntermediateSingleton
