module

public import CQL.Math.ChainRecurrence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Internal recurrence of the recurrent set

December 24, Corollary C.3, lines 3795–3806. For a fixed minimum time,
all nodes on sufficiently fine periodic chains must lie close to the
recurrent set. Move the nodes into this set and use forward invariance to
keep the entire new orbit segments inside it. Recurrence at a single fixed
minimum time suffices by repeatedly pairing adjacent steps.
-/

@[expose] public section
open Set Filter Relation
namespace CQL

/-- Pair consecutive steps of a periodic chain, traversing it twice if
necessary. In the odd case retain the unpaired final step and the possibility
of a matching initial step. -/
private theorem pair_cycle {E : Type*} {R S : E → E → Prop} {p : E}
    (pair : ∀ {x y z}, R x y → R y z → S x z)
    (hc : TransGen R p p) : TransGen S p p := by
  have split {q : E} (h : TransGen R p q) :
      (TransGen S p q ∧ ∀ {u v}, R u p → R q v → TransGen S u v) ∨
      ((∃ z, ReflTransGen S p z ∧ R z q) ∧ ∀ {u}, R u p → TransGen S u q) := by
    induction h with
    | single hr =>
      exact .inr ⟨⟨p, .refl, hr⟩, fun h₁ => .single (pair h₁ hr)⟩
    | @tail x y _ hr ih =>
      rcases ih with ⟨he, h⟩ | ⟨⟨z, hz, hzx⟩, h⟩
      · exact .inr ⟨⟨x, he.to_reflTransGen, hr⟩, fun h₁ => h h₁ hr⟩
      · exact .inl ⟨.tail' hz (pair hzx hr), fun h₁ h₂ => (h h₁).tail (pair hr h₂)⟩
  rcases split hc with ⟨he, _⟩ | ⟨⟨z, hz, hzp⟩, h⟩
  · exact he
  · exact TransGen.trans_right hz (h hzp)

variable {E : Type*} [MetricSpace E] {Ψ : ℝ → E → E} {D : Set E} {p : E} {T ε : ℝ}

/-- A common radius for moving nodes when segment lengths are in [T, 2T]. -/
theorem exists_chain_transfer_radius (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ r > (0:ℝ), r ≤ ε/4 ∧ ∀ t ∈ Icc T (2*T), ∀ x ∈ D, ∀ y ∈ D,
      dist x y < r → dist (Ψ t x) (Ψ t y) < ε/2 := by
  have hC : IsCompact (Icc T (2*T) ×ˢ D) := isCompact_Icc.prod hD
  have hu := hC.uniformContinuousOn_of_continuous
    (hΨ.mono (fun _ hx => ⟨hT.le.trans hx.1.1, hx.2⟩))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by linarith)
  refine ⟨min δ (ε/4), lt_min hδ (by linarith), min_le_right _ _, ?_⟩
  intro t ht x hx y hy hxy
  apply h (t,x) ⟨ht, hx⟩ (t,y) ⟨ht, hy⟩
  simpa [Prod.dist_eq] using hxy.trans_le (min_le_left δ (ε/4))

private theorem double_minimum_time (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hT : 0 < T)
    (h : ∀ ε > (0:ℝ), InternalChain Ψ D ε (Ici T) p p) :
    ∀ ε > (0:ℝ), InternalChain Ψ D ε (Ici (2*T)) p p := by
  intro ε hε
  obtain ⟨r, hr, hsmall, hflow⟩ := exists_chain_transfer_radius hD hΨ hT hε
  have hc := (h r hr).subdivide hadd hr hT
  refine InternalChain.iff_transGen.mpr (pair_cycle ?_ (InternalChain.iff_transGen.mp hc))
  rintro x y z ⟨hx, hy, t, ht, _, hjump⟩ ⟨_, hz, s, hs, _, hjump'⟩
  have ht0 := hT.le.trans ht.1
  refine ⟨hx, hz, s+t, show 2*T ≤ s+t by linarith [hs.1, ht.1],
    fun u hu => hmap u hu.1 hx, ?_⟩
  rw [hadd x hx s (hT.le.trans hs.1) t ht0]
  have hnear := hflow s hs _ (hmap t ht0 hx) y hy hjump
  linarith only [hnear, hsmall, hjump', hε, dist_triangle (Ψ s (Ψ t x)) (Ψ s y) z]

/-- At one fixed positive minimum time, arbitrarily accurate returning chains
already characterize recurrence on a compact positively invariant set. -/
theorem chainRecurrentIn_iff_fixed_time (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hT : 0 < T) :
    ChainRecurrentIn Ψ D p ↔ ∀ ε > (0:ℝ), InternalChain Ψ D ε (Ici T) p p := by
  refine ⟨fun hp ε hε => hp.2 ε hε T hT, fun h => ?_⟩
  have hp : p ∈ D := by
    obtain ⟨n, _, w, _, h0, _, hw, _⟩ := h 1 one_pos
    rw [← h0]
    exact hw 0 (Nat.zero_le n)
  have many (n : ℕ) : ∀ ε > (0:ℝ), InternalChain Ψ D ε (Ici (((n:ℝ)+1)*T)) p p := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_add, one_mul] using h
    | succ n ih =>
      have hpos : 0 < ((n:ℝ)+1)*T :=
        mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) hT
      intro ε hε
      apply (double_minimum_time hD hΨ hmap hadd hpos ih ε hε).mono le_rfl
      apply Ici_subset_Ici.mpr
      rw [Nat.cast_succ]
      linarith only [mul_nonneg (Nat.cast_nonneg n) hT.le]
  refine ⟨hp, ?_⟩
  intro ε hε U _
  obtain ⟨m, hm⟩ := exists_nat_ge (U/T)
  apply (many m ε hε).mono le_rfl
  exact Ici_subset_Ici.mpr ((div_le_iff₀ hT).mp (hm.trans (le_add_of_nonneg_right one_pos.le)))

/-- For a fixed minimum time, every sufficiently accurate return starts
near the recurrent set. The accuracy can be chosen uniformly on D. -/
private theorem near_recurrent (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ x ∈ D, InternalChain Ψ D δ (Icc T (2*T)) x x →
      ∃ y, ChainRecurrentIn Ψ D y ∧ dist x y < r := by
  refine hD.induction_on (p := fun S => ∃ δ > (0:ℝ), ∀ x ∈ S,
    InternalChain Ψ D δ (Icc T (2*T)) x x → ∃ y, ChainRecurrentIn Ψ D y ∧ dist x y < r)
    ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ hx => hx.elim⟩
  · rintro _ _ hst ⟨δ, hδ, ht⟩
    exact ⟨δ, hδ, fun x hx => ht x (hst hx)⟩
  · rintro _ _ ⟨a, ha, hs⟩ ⟨b, hb, ht⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro x (hx | hx) hc
    · exact hs x hx (hc.mono (min_le_left _ _) Subset.rfl)
    · exact ht x hx (hc.mono (min_le_right _ _) Subset.rfl)
  · intro x hx
    by_cases h : ChainRecurrentIn Ψ D x
    · exact ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
        1, one_pos, fun _ hy _ => ⟨x, h, hy⟩⟩
    · rw [chainRecurrentIn_iff_fixed_time hD hΨ hmap hadd hT] at h
      push Not at h
      obtain ⟨ε, hε, hbad⟩ := h
      obtain ⟨δ, hδ, hsmall, hflow⟩ := exists_chain_transfer_radius hD hΨ hT hε
      refine ⟨Metric.ball x δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ),
        δ, hδ, ?_⟩
      intro y hy hc
      exact (hbad (hc.transfer hsmall hmap (fun z hz => ⟨z, hz, by rwa [dist_self]⟩)
        hflow hx hx hy hy)).elim

/-- Every intermediate node of a cycle starts a cycle, by rotation.
Thus it is enough to provide replacement nodes for cyclic points. -/
private theorem transfer_cycle {X : Type*} {R S A : X → X → Prop} {x : X}
    (hc : TransGen R x x) (hxx : A x x)
    (hproj : ∀ y, TransGen R y y → ∃ v, A y v)
    (hstep : ∀ {y z u v}, R y z → A y u → A z v → S u v) : TransGen S x x := by
  have move {y : X} (h : TransGen R x y) (hback : ReflTransGen R y x)
      {v : X} (hv : A y v) : TransGen S x v := by
    induction h generalizing v with
    | single hr => exact .single (hstep hr hxx hv)
    | @tail z y hpre hr ih =>
      obtain ⟨u, hu⟩ := hproj z ((TransGen.head' hr hback).trans hpre)
      exact (ih (hback.head hr) hu).tail (hstep hr hu hv)
  exact move hc .refl hxx

/-- Every recurrent point returns by chains entirely inside the recurrent
set. This makes no assertion of transitivity between different components. -/
theorem ChainRecurrentIn.internal (hp : ChainRecurrentIn Ψ D p)
    (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x)) :
    ChainRecurrentIn Ψ {x | ChainRecurrentIn Ψ D x} p := by
  let R := {x | ChainRecurrentIn Ψ D x}
  have hmapR (t : ℝ) (ht : 0 ≤ t) : MapsTo (Ψ t) R R :=
    fun _ hx => ChainRecurrentIn.flow hx hD hΨ hmap hadd ht
  refine ⟨hp, ?_⟩
  intro ε hε T hT
  obtain ⟨r, hr, hsmall, hflow⟩ := exists_chain_transfer_radius hD hΨ hT hε
  obtain ⟨δ, hδ, hnear⟩ := near_recurrent hD hΨ hmap hadd hT hr
  have hmin := lt_min hr hδ
  have hc := (hp.2 _ hmin T hT).subdivide hadd hmin hT
  refine InternalChain.iff_transGen.mpr
    (transfer_cycle (A := fun x y => y ∈ R ∧ dist x y < r)
      (InternalChain.iff_transGen.mp hc) ⟨hp, by rwa [dist_self]⟩ ?_ ?_)
  · intro x hx
    obtain ⟨_, hs, _⟩ := TransGen.head'_iff.mp hx
    exact hnear x hs.1
      ((InternalChain.iff_transGen.mpr hx).mono (min_le_right _ _) Subset.rfl)
  · rintro x y u v hs ⟨hu, hxu⟩ ⟨hv, hyv⟩
    have hs' := InternalChain.Step.mono (min_le_left r δ) Subset.rfl x y hs
    exact hs'.transfer hsmall hmapR
      (fun t ht a ha b hb => hflow t ht a ha b hb.1) hu hv hxu hyv

end CQL
