module

public import CQL.Dynamics.JointSemiflow
public import CQL.Math.WindowTracking
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Scalar coordinates on compact joint limit sets

December 24, Appendix C.5, lines 3943–3980, physical pp. 76–77.
A strict crossing direction at every contact with a level gives a barrier
for internal chains. This replaces the scalar Lyapunov argument.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The properties of the physical limit set in A.5 used in Appendix C.
Equality invariance supplies preimages even though the flow is forward. -/
structure IsJointChainSet (T : ReducedTree S) (β : Sensitivity)
    (K : Set (Valuation S × Valuation S)) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  domain : K ⊆ jointStateDomain S
  invariant : ∀ t ≥ 0, jointFlow T β t '' K = K
  chain : InternallyChainTransitive (jointFlow T β) K

namespace IsJointChainSet
variable {T : ReducedTree S} {β : Sensitivity} {K : Set (Valuation S × Valuation S)}
  {u du : Valuation S × Valuation S → ℝ} {p q : Valuation S × Valuation S}

theorem flow_mem (hK : IsJointChainSet T β K) (hp : p ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    jointFlow T β t p ∈ K := by
  rw [← hK.invariant t ht]
  exact mem_image_of_mem _ hp

/-- On a compact invariant set a residual with exact unit exponential decay
vanishes. It suffices to take one time-one preimage of a maximizer. -/
theorem eq_zero_of_decay (hK : IsJointChainSet T β K) (hu : ContinuousOn u K)
    (decay : ∀ z ∈ K, u (jointFlow T β 1 z) = Real.exp (-1) * u z) (hp : p ∈ K) :
    u p = 0 := by
  obtain ⟨z,hz,hmax⟩ := hK.compact.exists_isMaxOn hK.nonempty hu.abs
  obtain ⟨y,hy,he⟩ : z ∈ jointFlow T β 1 '' K := by rwa [hK.invariant 1 zero_le_one]
  by_contra hn
  have pos : 0 < |u z| := (abs_pos.mpr hn).trans_le (hmax hp)
  have heq : |u z| = Real.exp (-1) * |u y| := by
    rw [← he,decay y hy,abs_mul,abs_of_pos (Real.exp_pos _)]
  have lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)
  exact (heq.trans_le (mul_le_mul_of_nonneg_left (hmax hy) (Real.exp_pos _).le)).not_gt
    (mul_lt_of_lt_one_left pos lt)

private theorem below_at_one {f f' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici 0) t)
    (hs : ∀ t ≥ 0, f t = c → f' t < 0) (h0 : f 0 ≤ c) :
    (∀ t ≥ 0, f t ≤ c) ∧ f 1 < c := by
  have le (t : ℝ) (ht : 0 ≤ t) : f t ≤ c :=
    image_le_of_deriv_right_lt_deriv_boundary
      ((HasDerivWithinAt.continuousOn hd).mono Icc_subset_Ici_self)
      (fun a ha => (hd a ha.1).mono (Ici_subset_Ici.mpr ha.1))
      (B := fun _ => c) h0 (fun a => hasDerivAt_const a c)
      (fun a ha => hs a ha.1) ⟨ht,le_rfl⟩
  refine ⟨le,(le 1 zero_le_one).lt_of_ne fun he => ?_⟩
  have hmax : IsMaxOn f (Ici 0) 1 := fun t ht => (le t ht).trans_eq he.symm
  have hloc := hmax.isLocalMax (Ici_mem_nhds one_pos)
  exact (hs 1 zero_le_one he).ne
    (hloc.hasDerivAt_eq_zero ((hd 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos)))

/-- An orbit starting in the closed sublevel set stays there and enters
its strict sublevel by time one. Compactness makes the strict margin uniform
over the starting points and, by the flow law, over durations at least one. -/
private theorem chain_sublevel (hK : IsJointChainSet T β K) (hu : ContinuousOn u K)
    (hd : ∀ z ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => u (jointFlow T β s z))
      (du (jointFlow T β t z)) (Ici 0) t)
    {c : ℝ} (hs : ∀ z ∈ K, u z = c → du z < 0)
    (hp : p ∈ K) (hp' : u p ≤ c) (hq : q ∈ K) : u q ≤ c := by
  let L := K ∩ u ⁻¹' Iic c
  have hL : IsCompact L := hK.compact.of_isClosed_subset
    (hu.preimage_isClosed_of_isClosed hK.compact.isClosed isClosed_Iic) inter_subset_left
  have trap (z) (hz : z ∈ L) :
      (∀ t ≥ 0, u (jointFlow T β t z) ≤ c) ∧ u (jointFlow T β 1 z) < c :=
    below_at_one (hd z hz.1) (fun t ht => hs _ (hK.flow_mem hz.1 ht))
      (by rw [jointFlow_zero T β (hK.domain hz.1)]; exact hz.2)
  have hf : ContinuousOn (jointFlow T β 1) L :=
    (jointFlow_continuousOn T β).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hz => ⟨zero_le_one,hK.domain hz.1⟩)
  obtain ⟨z,hz,hmax⟩ := hL.exists_isMaxOn ⟨p,hp,hp'⟩
    (hu.comp hf (fun _ hy => hK.flow_mem hy.1 zero_le_one))
  let m := u (jointFlow T β 1 z)
  have gap : 0 < c - m := sub_pos.mpr (trap z hz).2
  obtain ⟨δ,hδ,small⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.compact.uniformContinuousOn_of_continuous hu) (c - m) gap
  obtain ⟨n,_,w,d,h0,hn,hw,step⟩ := hK.chain p hp q hq δ hδ 1 one_pos
  have nodes (i : ℕ) (hi : i ≤ n) : u (w i) ≤ c := by
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      obtain ⟨hdur,_,hjump⟩ := step i hi
      have hwL : w i ∈ L := ⟨hw i (Nat.le_of_succ_le hi),ih (Nat.le_of_succ_le hi)⟩
      have ht := sub_nonneg.mpr hdur
      have hm : u (jointFlow T β (d i) (w i)) ≤ m := by
        have hmem : jointFlow T β (d i - 1) (w i) ∈ L :=
          ⟨hK.flow_mem hwL.1 ht,(trap _ hwL).1 _ ht⟩
        have h := hmax hmem
        change u (jointFlow T β 1 (jointFlow T β (d i - 1) (w i))) ≤ m at h
        rwa [← jointFlow_add T β (hK.domain hwL.1) zero_le_one ht, add_sub_cancel] at h
      have h := small _ (hK.flow_mem hwL.1 (zero_le_one.trans hdur)) _ (hw _ hi) hjump
      rw [Real.dist_eq] at h
      linarith only [hm, (abs_lt.mp h).1]
  exact hn ▸ nodes n le_rfl

/-- Every level of a dense set has a single strict derivative direction at
contact, chosen separately for that level. Thus two points of an internal
chain transitive set cannot have distinct values of the scalar. -/
theorem scalar_eq_of_contact (hK : IsJointChainSet T β K) (hu : ContinuousOn u K)
    (hd : ∀ z ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => u (jointFlow T β s z))
      (du (jointFlow T β t z)) (Ici 0) t)
    {s : Set ℝ} (hs : Dense s)
    (sign : ∀ c ∈ s, (∀ z ∈ K, u z = c → du z < 0) ∨ (∀ z ∈ K, u z = c → 0 < du z))
    (hp : p ∈ K) (hq : q ∈ K) : u p = u q := by
  have no_lt (x) (hx : x ∈ K) (y) (hy : y ∈ K) (h : u x < u y) : False := by
    obtain ⟨c,hc,hx',hy'⟩ := hs.exists_between h
    rcases sign c hc with hn | hpos
    · exact hy'.not_ge (hK.chain_sublevel hu hd hn hx hx'.le hy)
    · exact (neg_lt_neg hx').not_ge (hK.chain_sublevel (u := fun z => -u z)
        (du := fun z => -du z) hu.neg (fun z hz t ht => (hd z hz t ht).neg)
        (fun z hz he => neg_neg_of_pos (hpos z hz (neg_inj.mp he))) hy (neg_le_neg hy'.le) hx)
  exact le_antisymm (le_of_not_gt (no_lt q hq p hp)) (le_of_not_gt (no_lt p hp q hq))

end IsJointChainSet
end CQL
