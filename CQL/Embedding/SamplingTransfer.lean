module

public import CQL.Embedding.Thinning
public import CQL.Embedding.Periodic
public import CQL.Welfare.RobustEscapeOrder

/-!
# Stochastic lift of avoidance, observable variation and periodicity

December 24, lines 5555–5562. The lift preserves the whole limit set.
The first two consequences use the existing three-class exclusion and
nonconvergence theorems. Only the last implication requires selection
of a periodic orbit in the three-class model.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Embedding
open Cycling Probability

universe w

private theorem state_inverse {A B : Type*} (a : A ≃ B) (q : Pair A) :
    TableRelabel.state a.symm (TableRelabel.state a q) = q := by
  ext <;> simp [TableRelabel.state]

theorem relabeled_limits {S I : Type*} [Fintype S] [Fintype I] (e : S ≃ I)
    (z : ℕ → Pair S) :
    subsequentialLimits (TableRelabel.state e ∘ z) =
      TableRelabel.state e '' subsequentialLimits z := by
  ext q
  constructor
  · rintro ⟨u,hu,hq⟩
    refine ⟨TableRelabel.state e.symm q, ⟨u,hu,?_⟩, state_inverse e.symm q⟩
    exact (((TableRelabel.state_continuous e.symm).tendsto _).comp hq).congr'
      (.of_forall fun i => state_inverse e (z (u i)))
  · rintro ⟨a,⟨u,hu,ha⟩,rfl⟩
    exact ⟨u,hu,((TableRelabel.state_continuous e).tendsto _).comp ha⟩

theorem variation_of_propensity {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (z : ℕ → Pair S)
    (hn : ¬∃ p, Tendsto (fun n => propensity T β (z n).1) atTop (𝓝 p)) :
    Robust.ObservableVariation T β z := by
  have hq : Continuous (logitProfile T.support β) :=
    (continuous_logitProfile_joint T.support).comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (selectionMass T) :=
    continuous_pi fun i => continuous_selectionMass_profile T i
  have h : ¬∃ q, Tendsto (fun n => logitProfile T.support β (z n).1) atTop (𝓝 q) := by
    rintro ⟨q,h⟩
    exact hn ⟨_,(hp.tendsto q).comp h⟩
  exact ⟨fun ⟨v,hv⟩ => h ⟨_, (hq.tendsto v).comp hv⟩,h,hn⟩

private theorem state_at {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    {U : ReducedTree S} {T : ReducedTree I} {e : S ≃ I} (h : TableRelabel U T e)
    (β : Sensitivity) (u : Valuation I) :
    TableRelabel.state e (u ∘ e, propensity U β (u ∘ e)) = (u, propensity T β u) := by
  have hu : (u ∘ e) ∘ e.symm = u := by funext i; simp
  refine Prod.ext hu (funext fun i => ?_)
  change propensity U β (u ∘ e) (e.symm i) = propensity T β u i
  rw [← h.propensity_eq, e.apply_symm_apply, hu]

theorem core_relabel {k : ℕ} (p : Table k) {Ω : Type w} (X : PhysicalDraws Ω k)
    (κ : Prior (Labels k)) (v₀ : Valuation (Labels k)) (x : Ω) :
    subsequentialLimits (observedPair (coreDraws p X) (corePrior κ) (left v₀) x) =
      TableRelabel.state (Objective.canonicalLabels (core p).tree) ''
        subsequentialLimits (jointObservationState (Objective.canonical (core p).tree)
          (coreDraws p X) (corePrior κ) (left v₀) x) := by
  have he := observedPair_relabel (core p).tree (coreDraws p X) (corePrior κ) (left v₀) x
  exact (congrArg subsequentialLimits he).trans (relabeled_limits _ _)

variable {k : ℕ} {p : Table k} {Ω : Type w} [MeasurableSpace Ω] [MeasurableSpace (Cell k)]
  {X : PhysicalDraws Ω k} {P : Measure Ω} [IsProbabilityMeasure P]
  {β : Sensitivity} {κ : Prior (Labels k)} {v₀ : Valuation (Labels k)}
  (hs : ObjectiveSampling (A := Cell k) (Objective.canonical (enlarged p)) (Objective.rewards (enlarged p))
    X P β κ v₀)
include hs

theorem observed_exclusion (he : Robust.EquilibriumExcluded.{0,0,w} (core p) β)
    (v : Valuation (Labels k)) (hv : IsSVE (enlarged p) β v) :
    ∀ᵐ x ∂P, (v, propensity (enlarged p) β v) ∉ subsequentialLimits (observedPair X κ v₀ x) := by
  let T := (core p).tree
  let e := Objective.canonicalLabels T
  let w := left v ∘ e
  have hr := Objective.canonical_reduction T
  obtain ⟨hleft,hlift⟩ := (sve_iff p β v).mp hv
  have hw : IsSVE (Objective.canonical T).reducedTree β w := (hr.sve_iff β w).mpr hleft
  have ha := he hr (core_sampling hs) (Objective.canonical_moments T) w hw
  filter_upwards [observed_limits hs, ha] with x hx hn
  rw [hx, core_relabel p X κ v₀ x]
  rintro ⟨q,⟨a,ha,haq⟩,hq⟩
  have heq := state_at hr β (left v)
  have hl : liftJoint p (left v, propensity T β (left v)) =
      (v, propensity (enlarged p) β v) := by
    refine Prod.ext hlift.symm ?_
    exact (lift_propensity p (left v) β).trans (congrArg (propensity (enlarged p) β) hlift.symm)
  exact hn ((TableRelabel.state_injective e
    (haq.trans (((liftJoint_injective p) (hq.trans hl.symm)).trans heq.symm))) ▸ ha)

theorem observed_variation (he : Robust.PhysicalVariation.{0,0,w} (core p) β) :
    ∀ᵐ x ∂P, Robust.ObservableVariation (enlarged p) β (observedPair X κ v₀ x) := by
  let T := (core p).tree
  let e := Objective.canonicalLabels T
  have hr := Objective.canonical_reduction T
  have ha := he hr (core_sampling hs) (Objective.canonical_moments T)
  filter_upwards [ha, sample_explained hs, core_unbounded hs] with x hv hx hi
  apply variation_of_propensity
  rintro ⟨q,hq⟩
  have hc : Tendsto (Calendar.count mark (fun u => X.arm u x)) atTop atTop := hi
  let d := Calendar.date mark (fun u => X.arm u x)
  apply hv.2.2
  refine ⟨fun j => q (.inl (e j)) / mass p, tendsto_pi_nhds.mpr fun j => ?_⟩
  have hq' := (tendsto_pi_nhds.mp hq (.inl (e j))).div_const (mass p)
  refine (hq'.comp (Calendar.strict_date hc).tendsto_atTop).congr' (.of_forall fun n => ?_)
  have hd : coreCount X (d n) x = n := (Calendar.hit_date hc n).1
  change propensity (enlarged p) β (pathValue X κ v₀ (d n) x) (.inl (e j)) / mass p = _
  rw [propensity_left, core_path κ v₀ hx, hd, mul_div_cancel_left₀ _ (mass_pos p).ne']
  exact hr.propensity_eq β
    (retainedValue (Objective.canonical T) (coreDraws p X) (corePrior κ) (left v₀) n x) j

theorem observed_periodic_transfer (h : Robust.SelectedOrbit.{0,0,w} (core p) β) :
    ∀ᵐ x ∂P, IsNonconstantJointOrbit (enlarged p) β
      (subsequentialLimits (observedPair X κ v₀ x)) := by
  have hr := Objective.canonical_reduction (core p).tree
  filter_upwards [observed_limits hs,
    h hr (core_sampling hs) (Objective.canonical_moments _)] with x he hp
  rw [he, core_relabel p X κ v₀ x]
  exact periodic_joint_image p (Robust.periodic_image hr hp)

end CQL.Embedding
