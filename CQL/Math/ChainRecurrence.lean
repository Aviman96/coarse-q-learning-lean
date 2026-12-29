module

public import CQL.Math.ChainPerturbation
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Compactness and equality invariance of the recurrent set

December 24, Lemma C.2, lines 3693–3699, and Corollary C.3, lines
3795–3806. On a compact positively invariant set, the last segment of
a fine return chain supplies an approximate preimage. Its limit is an
actual recurrent preimage. Each connected component of the recurrent
set is then compact and invariant with equality.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace CQL

variable {E : Type*} [MetricSpace E] {Ψ : ℝ → E → E} {D : Set E} {p q : E}
  {T t ε r : ℝ}

/-- Only the final jump changes when moving the terminal point. -/
theorem InternalChain.move_endpoint {x : E} (hc : InternalChain Ψ D r (Ici T) p q)
    (hx : x ∈ D) (hε : r + dist q x ≤ ε) : InternalChain Ψ D ε (Ici T) p x := by
  obtain ⟨y, hinit, hy, _, s, hs, hstay, hjump⟩ :=
    Relation.TransGen.tail'_iff.mp (iff_transGen.mp hc)
  have hr : r ≤ ε := (le_add_of_nonneg_right dist_nonneg).trans hε
  refine iff_transGen.mpr (Relation.TransGen.tail'
    (Relation.ReflTransGen.mono (Step.mono hr Subset.rfl) p y hinit)
    ⟨hy, hx, s, hs, hstay, ?_⟩)
  exact (dist_triangle _ q _).trans_lt ((add_lt_add_left hjump _).trans_le hε)

/-- An exact orbit at the start can be absorbed into the first segment. -/
theorem InternalChain.of_flow_start (hc : InternalChain Ψ D ε (Ici T) (Ψ t p) q)
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hp : p ∈ D) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    InternalChain Ψ D ε (Ici T) p q := by
  obtain ⟨y, ⟨_, hy, s, hs, _, hjump⟩, htail⟩ :=
    Relation.TransGen.head'_iff.mp (iff_transGen.mp hc)
  refine iff_transGen.mpr (Relation.TransGen.head' ?_ htail)
  refine ⟨hp, hy, s+t, le_add_of_le_of_nonneg hs ht, fun a ha => hmap a ha.1 hp, ?_⟩
  rwa [hadd p hp s (hT.trans hs) t ht]

private theorem approx_preimage (hp : ChainRecurrentIn Ψ D p)
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (ht : 0 ≤ t) (hε : 0 < ε) (hT : 0 < T) :
    ∃ y ∈ D, dist (Ψ t y) p < ε ∧ InternalChain Ψ D ε (Ici T) p y := by
  have hc := hp.2 ε hε (T+t) (add_pos_of_pos_of_nonneg hT ht)
  obtain ⟨x, hinit, hx, _, s, hs, _, hjump⟩ :=
    Relation.TransGen.tail'_iff.mp (InternalChain.iff_transGen.mp hc)
  have hs' : T ≤ s-t := le_sub_iff_add_le.mpr hs
  have hs0 := hT.le.trans hs'
  have hy := hmap (s-t) hs0 hx
  refine ⟨Ψ (s-t) x, hy, ?_, ?_⟩
  · rwa [← hadd x hx t ht (s-t) hs0, add_sub_cancel]
  · have hI : Ici (T+t) ⊆ Ici T := Ici_subset_Ici.mpr (le_add_of_nonneg_right ht)
    refine InternalChain.iff_transGen.mpr (Relation.TransGen.tail'
      (Relation.ReflTransGen.mono (InternalChain.Step.mono le_rfl hI) p x hinit)
      ⟨hx, hy, s-t, hs', fun a ha => hmap a ha.1 hx, ?_⟩)
    rwa [dist_self]

/-- Every time map carries recurrent points to recurrent points. Apply it
to every node, using commutation with each flow segment. -/
theorem ChainRecurrentIn.flow (hp : ChainRecurrentIn Ψ D p) (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (ht : 0 ≤ t) : ChainRecurrentIn Ψ D (Ψ t p) := by
  have hcont : ContinuousOn (Ψ t) D :=
    hΨ.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)
  refine ⟨hmap t ht hp.1, ?_⟩
  intro ε hε T hT
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hcont) ε hε
  obtain ⟨n, hn, w, d, h0, hlast, hw, hd⟩ := hp.2 δ hδ T hT
  refine ⟨n, hn, Ψ t ∘ w, d, congrArg _ h0, congrArg _ hlast,
    fun i hi => hmap t ht (hw i hi), ?_⟩
  intro i hi
  obtain ⟨hs, _, hjump⟩ := hd i hi
  have hs0 : 0 ≤ d i := hT.le.trans hs
  have hx := hw i hi.le
  refine ⟨hs, fun a ha => hmap a ha.1 (hmap t ht hx), ?_⟩
  change dist (Ψ (d i) (Ψ t (w i))) (Ψ t (w (i+1))) < ε
  rw [← hadd _ hx _ hs0 t ht, add_comm, hadd _ hx t ht _ hs0]
  exact hu _ (hmap _ hs0 hx) _ (hw _ hi) hjump

/-- The recurrent set of a continuous semiflow on a compact positively
invariant set is compact, allowing the empty set. -/
theorem isCompact_chainRecurrentIn (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x)) :
    IsCompact {p | ChainRecurrentIn Ψ D p} := by
  refine hD.of_isClosed_subset (isSeqClosed_iff_isClosed.mp ?_) (fun _ hp => hp.1)
  intro z p hz hp
  exact chainRecurrentIn_of_tendsto (Φ := fun _ => Ψ) hD (fun _ => hadd) hΨ hmap
    (fun _ _ _ hε => Eventually.of_forall fun _ _ _ _ _ => by rwa [dist_self])
    (Eventually.of_forall hz) hp

/-- Shorten the last segment by t, then take a compact limit of the resulting
approximate preimages. The new initial point flows exactly to the old one,
so it admits genuine returning chains for every tolerance and minimum time. -/
theorem image_chainRecurrentIn_eq (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (t : ℝ) (ht : 0 ≤ t) :
    Ψ t '' {p | ChainRecurrentIn Ψ D p} = {p | ChainRecurrentIn Ψ D p} := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ChainRecurrentIn.flow hp hD hΨ hmap hadd ht
  · intro p hp
    let δ (n : ℕ) := 1 / ((n:ℝ)+1)
    have hpos (n : ℕ) : 0 < (n:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    choose y hy hclose hchain using fun n => approx_preimage hp hmap hadd ht
      (show 0 < δ n from one_div_pos.mpr (hpos n)) (hpos n)
    obtain ⟨x, hx, j, hj, hlim⟩ := hD.tendsto_subseq hy
    have hδ : Tendsto (δ ∘ j) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hj.tendsto_atTop
    have heq : Ψ t x = p := by
      have hcont : ContinuousOn (Ψ t) D :=
        hΨ.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨ht, hz⟩)
      have h₁ := (hcont x hx).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hy (j n)⟩)
      have h₂ : Tendsto (Ψ t ∘ (y ∘ j)) atTop (𝓝 p) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [hδ.eventually (gt_mem_nhds hε)] with n hn
        exact (hclose (j n)).trans hn
      exact tendsto_nhds_unique h₁ h₂
    refine ⟨x, ⟨hx, ?_⟩, heq⟩
    intro ε hε T hT
    have hhalf : 0 < ε/2 := by linarith
    have htime : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop
    obtain ⟨n, hn, hδn, hxn⟩ := ((htime.eventually_ge_atTop T).and
      ((hδ.eventually (gt_mem_nhds hhalf)).and (Metric.tendsto_nhds.mp hlim _ hhalf))).exists
    have hdist : δ (j n) + dist (y (j n)) x ≤ ε := by
      change δ (j n) < ε/2 at hδn
      change dist (y (j n)) x < ε/2 at hxn
      linarith
    have hc := (hchain (j n)).move_endpoint hx hdist
    rw [← heq] at hc
    exact (hc.mono le_rfl (Ici_subset_Ici.mpr (hn.trans (le_add_of_nonneg_right one_pos.le))))
      |>.of_flow_start hmap hadd hx hT.le ht

/-- A recurrent point belongs to a compact connected invariant part of the
recurrent set. Its connected component contains every forward image of each
member, as well as each recurrent preimage of a member. -/
theorem ChainRecurrentIn.exists_compact_connected_invariant (hp : ChainRecurrentIn Ψ D p)
    (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hzero : ∀ x ∈ D, Ψ 0 x = x) :
    ∃ K : Set E, p ∈ K ∧ IsCompact K ∧ IsConnected K ∧
      K ⊆ {x | ChainRecurrentIn Ψ D x} ∧ ∀ t ≥ 0, Ψ t '' K = K := by
  let R := {x | ChainRecurrentIn Ψ D x}
  have hR : IsCompact R := isCompact_chainRecurrentIn hD hΨ hmap hadd
  have horbit (x : E) (hx : x ∈ R) (t : ℝ) (ht : 0 ≤ t) :
      Ψ t x ∈ connectedComponentIn R x := by
    let f := fun s : ℝ => Ψ s x
    have hcont : ContinuousOn f (Ici 0) :=
      hΨ.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx.1⟩)
    have hin : f '' Ici 0 ⊆ R := by
      rintro _ ⟨s, hs, rfl⟩
      exact ChainRecurrentIn.flow hx hD hΨ hmap hadd hs
    have hx' : x ∈ f '' Ici 0 := ⟨0, le_rfl, hzero x hx.1⟩
    exact (isPreconnected_Ici.image f hcont).subset_connectedComponentIn hx' hin ⟨t, ht, rfl⟩
  have hpR : p ∈ R := hp
  refine ⟨connectedComponentIn R p, mem_connectedComponentIn hpR, ?_,
    isConnected_connectedComponentIn_iff.mpr hpR, connectedComponentIn_subset R p, ?_⟩
  · let : CompactSpace R := isCompact_iff_compactSpace.mp hR
    rw [connectedComponentIn_eq_image hpR]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · intro s hs
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [connectedComponentIn_eq hx]
      exact horbit _ (connectedComponentIn_subset R p hx) s hs
    · intro y hy
      have hinv : Ψ s '' R = R := image_chainRecurrentIn_eq hD hΨ hmap hadd s hs
      obtain ⟨x, hx, rfl⟩ : y ∈ Ψ s '' R := by
        rw [hinv]
        exact connectedComponentIn_subset R p hy
      refine ⟨x, ?_, rfl⟩
      rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq (horbit x hx s hs)]
      exact mem_connectedComponentIn hx

end CQL
