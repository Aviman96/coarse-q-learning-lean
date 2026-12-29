module

public import CQL.Dynamics.OneClassConvergence
public import CQL.Math.WindowTracking
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-!
# Scalar coordinates on normalized chain sets

December 24, equation (6) and Appendix C.5, lines 3943–3980, physical
pp. 76–77. The forward flow is constructed from A.2. A moving scalar
bound with a uniform gap after time one prevents chain crossings.
-/

@[expose] public section
noncomputable section
open Set

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

/-- The normalized flow at nonnegative times, in time-first order. -/
def normalizedFlow (t : ℝ) (p : Valuation S) : Valuation S :=
  (exists_unique_normalized_forward T β p).choose t

theorem normalizedFlow_zero (p : Valuation S) : normalizedFlow T β 0 p = p :=
  (exists_unique_normalized_forward T β p).choose_spec.1

theorem normalizedFlow_trajectory (p : Valuation S) :
    IsNormalizedTrajectoryOn T β (fun t => normalizedFlow T β t p) (Ici 0) :=
  (exists_unique_normalized_forward T β p).choose_spec.2.1

theorem normalizedFlow_unique {p : Valuation S} {v : ℝ → Valuation S} (h0 : v 0 = p)
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    EqOn v (fun t => normalizedFlow T β t p) (Ici 0) :=
  (exists_unique_normalized_forward T β p).choose_spec.2.2 v h0 hv

theorem normalizedFlow_add (p : Valuation S) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    normalizedFlow T β (t+s) p = normalizedFlow T β t (normalizedFlow T β s p) := by
  have shift : IsNormalizedTrajectoryOn T β (fun r => normalizedFlow T β (r+s) p) (Ici 0) := by
    intro r hr
    have hd : HasDerivWithinAt (fun x : ℝ => x+s) 1 (Ici 0) r :=
      ((hasDerivAt_id' r).add_const s).hasDerivWithinAt
    simpa only [Function.comp_def,one_smul] using
      (normalizedFlow_trajectory T β p (r+s) (add_nonneg hr hs)).scomp r hd
        (fun x hx => add_nonneg hx hs)
  exact normalizedFlow_unique T β (by simp) shift ht

/-- The nonempty compact invariant internally chain transitive sets in C.5,
now with normalized valuations as the entire state. -/
structure IsNormalizedChainSet (K : Set (Valuation S)) : Prop where
  nonempty : K.Nonempty
  compact : IsCompact K
  invariant : ∀ t ≥ 0, normalizedFlow T β t '' K = K
  chain : InternallyChainTransitive (normalizedFlow T β) K

namespace IsNormalizedChainSet
variable {T β} {K : Set (Valuation S)} {u du : Valuation S → ℝ} {p q : Valuation S}

theorem flow_mem (hK : IsNormalizedChainSet T β K) (hp : p ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    normalizedFlow T β t p ∈ K := by
  rw [← hK.invariant t ht]
  exact mem_image_of_mem _ hp

/-- Continuous dependence on initial valuations inside the invariant set. -/
theorem flow_continuousOn (hK : IsNormalizedChainSet T β K) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (normalizedFlow T β t) K := by
  have hloc : LocallyLipschitzOn K (normalizedDrift T β) := by
    intro y _
    have hd : ContDiffAt ℝ 1 (normalizedDrift T β) y :=
      (contDiff_normalizedDrift T β).contDiffAt.of_le (by simp)
    obtain ⟨L,U,hU,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK.compact
  suffices lip : LipschitzOnWith ⟨Real.exp (L*t),(Real.exp_pos _).le⟩ (normalizedFlow T β t) K from
    lip.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have curve (p : Valuation S) : IsIntegralCurveOn (fun s => normalizedFlow T β s p)
      (fun _ => normalizedDrift T β) (Icc 0 t) :=
    (normalizedFlow_trajectory T β p).mono Icc_subset_Ici_self
  have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => normalizedDrift T β)
    (s := fun _ => K) (fun _ _ => hL) (curve x).continuousOn
    (fun a ha => ((curve x) a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun _ ha => hK.flow_mem hx ha.1) (curve y).continuousOn
    (fun a ha => ((curve y) a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
    (fun _ ha => hK.flow_mem hy ha.1)
    (δ := dist x y) (by simp only [normalizedFlow_zero,le_refl]) t ⟨ht,le_rfl⟩
  change dist _ _ ≤ Real.exp (L*t) * dist x y
  simpa only [sub_zero,mul_comm (dist x y)] using h

/-- At each extremum on the set there is an interior time on an orbit
realizing it. The derivative of the observable vanishes there. -/
theorem derivative_zero_at_extremum (hK : IsNormalizedChainSet T β K)
    (hd : ∀ v ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => u (normalizedFlow T β s v))
      (du (normalizedFlow T β t v)) (Ici 0) t)
    (hp : p ∈ K) (he : IsExtrOn u K p) : du p = 0 := by
  obtain ⟨v,hv,h1⟩ : p ∈ normalizedFlow T β 1 '' K := by rwa [hK.invariant 1 zero_le_one]
  have hm : MapsTo (fun t => normalizedFlow T β t v) (Ici 0) K := fun _ ht => hK.flow_mem hv ht
  have hl := (he.comp_of_mapsTo hm h1).isLocalExtr (Ici_mem_nhds one_pos)
  rw [← h1]
  exact hl.hasDerivAt_eq_zero ((hd v hv 1 zero_le_one).hasDerivAt (Ici_mem_nhds one_pos))

/-- The minimum and maximum of a constant-target coordinate both equal
its target. The target need only be constant on the invariant set. -/
theorem valuation_eq_of_constant_assessment (hK : IsNormalizedChainSet T β K) {i : S} {c : ℝ}
    (hc : ∀ v ∈ K, assessment T β v i = c) (hp : p ∈ K) : p i = c := by
  have at_extreme (x) (hx : x ∈ K) (he : IsExtrOn (fun v => v i) K x) : x i = c := by
    have h := hK.derivative_zero_at_extremum (du := fun v => normalizedDrift T β v i)
      (fun v _ t ht => hasDerivWithinAt_pi.mp (normalizedFlow_trajectory T β v t ht) i) hx he
    exact (sub_eq_zero.mp h).symm.trans (hc x hx)
  obtain ⟨x,hx,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty (continuous_apply i).continuousOn
  obtain ⟨y,hy,hmax⟩ := hK.compact.exists_isMaxOn hK.nonempty (continuous_apply i).continuousOn
  exact le_antisymm ((hmax hp).trans_eq (at_extreme y hy hmax.isExtrOn))
    ((at_extreme x hx hmin.isExtrOn).symm.trans_le (hmin hp))

/-- For a strictly downward contact level, compactness yields a band of
uniformly negative drift. Compare with a line of small negative slope for
one unit of time and then with a constant at its endpoint. -/
private theorem chain_sublevel (hK : IsNormalizedChainSet T β K)
    (hu : ContinuousOn u K) (hdu : ContinuousOn du K)
    (hd : ∀ v ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => u (normalizedFlow T β s v))
      (du (normalizedFlow T β t v)) (Ici 0) t)
    {c : ℝ} (hs : ∀ v ∈ K, u v = c → du v < 0)
    (hp : p ∈ K) (hp' : u p ≤ c) (hq : q ∈ K) : u q ≤ c := by
  let g (v : Valuation S) := max |u v - c| (-du v)
  have hg : ContinuousOn g K := (hu.sub continuousOn_const).abs.sup hdu.neg
  obtain ⟨z,hz,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty hg
  have pos : 0 < g z := by
    by_cases he : u z = c
    · exact (neg_pos.mpr (hs z hz he)).trans_le (le_max_right _ _)
    · exact (abs_pos.mpr (sub_ne_zero.mpr he)).trans_le (le_max_left _ _)
  let δ := g z / 2
  have hδ : 0 < δ := half_pos pos
  have band (v) (hv : v ∈ K) (hb : |u v - c| ≤ δ) : du v < -δ := by
    have big : δ < max |u v - c| (-du v) := (half_lt_self pos).trans_le (hmin hv)
    simpa using neg_lt_neg ((lt_max_iff.mp big).resolve_left hb.not_gt)
  have margin (v) (hv : v ∈ K) (hc : u v ≤ c) (t : ℝ) (ht : 1 ≤ t) :
      u (normalizedFlow T β t v) ≤ c - δ := by
    have cont : ContinuousOn (fun s => u (normalizedFlow T β s v)) (Ici 0) :=
      fun r hr => (hd v hv r hr).continuousWithinAt
    have early : u (normalizedFlow T β 1 v) ≤ c - δ * 1 := by
      refine image_le_of_deriv_right_lt_deriv_boundary (B := fun r => c - δ*r)
        (cont.mono Icc_subset_Ici_self)
        (fun r hr => (hd v hv r hr.1).mono (Ici_subset_Ici.mpr hr.1))
        (by simpa [normalizedFlow_zero] using hc)
        (fun r => (hasDerivAt_const r c).sub ((hasDerivAt_id' r).const_mul δ))
        ?_ ⟨zero_le_one,le_rfl⟩
      intro r hr he
      simp only [zero_sub,mul_one]
      apply band _ (hK.flow_mem hv hr.1)
      rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hδ.le hr.1)]
      exact mul_le_of_le_one_right hδ.le hr.2.le
    rw [mul_one] at early
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => c-δ)
      (cont.mono (show Icc 1 t ⊆ Ici 0 from fun _ hr => zero_le_one.trans hr.1))
      (fun r hr => (hd v hv r (zero_le_one.trans hr.1)).mono
        (Ici_subset_Ici.mpr (zero_le_one.trans hr.1))) early (fun r => hasDerivAt_const r _)
      ?_ ⟨ht,le_rfl⟩
    intro r hr he
    apply lt_trans (band _ (hK.flow_mem hv (zero_le_one.trans hr.1)) ?_) (neg_lt_zero.mpr hδ)
    rw [he,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hδ.le]
  obtain ⟨ε,hε,small⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.compact.uniformContinuousOn_of_continuous hu) δ hδ
  obtain ⟨n,_,w,d,h0,hn,hw,step⟩ := hK.chain p hp q hq ε hε 1 one_pos
  have nodes (i : ℕ) (hi : i ≤ n) : u (w i) ≤ c := by
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      obtain ⟨hdur,_,hjump⟩ := step i hi
      have hwi := hw i (Nat.le_of_succ_le hi)
      have hm := margin _ hwi (ih (Nat.le_of_succ_le hi)) _ hdur
      have close := small _ (hK.flow_mem hwi (zero_le_one.trans hdur)) _ (hw _ hi) hjump
      rw [Real.dist_eq] at close
      linarith only [hm, (abs_lt.mp close).1]
  exact hn ▸ nodes n le_rfl

/-- A scalar with a continuous orbital derivative is constant on the set
if contacts at each level of a dense set have one strict direction. -/
theorem scalar_eq_of_contact (hK : IsNormalizedChainSet T β K)
    (hu : ContinuousOn u K) (hdu : ContinuousOn du K)
    (hd : ∀ v ∈ K, ∀ t ≥ 0, HasDerivWithinAt (fun s => u (normalizedFlow T β s v))
      (du (normalizedFlow T β t v)) (Ici 0) t)
    {s : Set ℝ} (hs : Dense s)
    (sign : ∀ c ∈ s, (∀ v ∈ K, u v = c → du v < 0) ∨ (∀ v ∈ K, u v = c → 0 < du v))
    (hp : p ∈ K) (hq : q ∈ K) : u p = u q := by
  have no_lt (x) (hx : x ∈ K) (y) (hy : y ∈ K) (h : u x < u y) : False := by
    obtain ⟨c,hc,hx',hy'⟩ := hs.exists_between h
    rcases sign c hc with hn | hpos
    · exact hy'.not_ge (hK.chain_sublevel hu hdu hd hn hx hx'.le hy)
    · exact (neg_lt_neg hx').not_ge (hK.chain_sublevel (u := fun v => -u v)
        (du := fun v => -du v) hu.neg hdu.neg (fun v hv t ht => (hd v hv t ht).neg)
        (fun v hv he => neg_neg_of_pos (hpos v hv (neg_inj.mp he))) hy (neg_le_neg hy'.le) hx)
  exact le_antisymm (le_of_not_gt (no_lt q hq p hp)) (le_of_not_gt (no_lt p hp q hq))

/-- A nonempty invariant singleton of the normalized system is an SVE. -/
theorem eq_singleton_of_subsingleton (hK : IsNormalizedChainSet T β K) (hs : K.Subsingleton) :
    ∃ v, IsSVE T β v ∧ K = {v} := by
  obtain ⟨v,hv⟩ := hK.nonempty
  refine ⟨v,funext fun i => ?_,hs.eq_singleton_of_mem hv⟩
  exact hK.valuation_eq_of_constant_assessment (fun w hw => by rw [hs hw hv]) hv

/-- Extra.C.scalar for the normalized equation. The special coordinate
may also have a constant target. No isolation hypothesis on SVEs is used. -/
theorem eq_singleton_of_oneClass (hK : IsNormalizedChainSet T β K)
    (hc : ∃ j : S, ∀ i ≠ j, ∃ d : ℝ, ∀ v ∈ K, assessment T β v i = d) :
    ∃ v, IsSVE T β v ∧ K = {v} := by
  obtain ⟨j,hc⟩ := hc
  obtain ⟨p,hp⟩ := hK.nonempty
  have line (v) (hv : v ∈ K) : v = Function.update p j (v j) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    rw [Function.update_of_ne hi]
    obtain ⟨d,hd⟩ := hc i hi
    exact (hK.valuation_eq_of_constant_assessment hd hv).trans
      (hK.valuation_eq_of_constant_assessment hd hp).symm
  let du (v : Valuation S) := normalizedDrift T β v j
  have along (v) (hv : v ∈ K) {c : ℝ} (he : v j = c) : du v = oneClassField T β j p c := by
    change assessment T β v j - v j = assessment T β (Function.update p j c) j - c
    rw [he, ← show v = Function.update p j c from he ▸ line v hv]
  have hdu : Continuous du := (continuous_apply j).comp (contDiff_normalizedDrift T β).continuous
  have dense := dense_ne_zero_of_analytic (analytic_oneClassField T β j p)
    (oneClassField_ne_zero T β j p)
  apply hK.eq_singleton_of_subsingleton
  intro v hv w hw
  have unique : v j = w j := by
    refine hK.scalar_eq_of_contact (continuous_apply j).continuousOn hdu.continuousOn
      (fun z _ t ht => hasDerivWithinAt_pi.mp (normalizedFlow_trajectory T β z t ht) j) dense ?_ hv hw
    intro c hne
    rcases lt_or_gt_of_ne hne with hn | hpos
    · exact Or.inl fun z hz he => (along z hz he).trans_lt hn
    · exact Or.inr fun z hz he => hpos.trans_eq (along z hz he).symm
  exact (line v hv).trans ((congrArg (Function.update p j) unique).trans (line w hw).symm)

end IsNormalizedChainSet
end CQL
