module

public import CQL.Embedding.Clock
public import CQL.Math.WindowTracking
public import CQL.Welfare.Accumulation

/-!
# Exact identification of the lifted limit sets

December 24, lines 5549–5561. Sequence limits are transported in both
directions. The frequency and sufficient reward blocks scale by h, while
the original valuation coordinates are unchanged.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Embedding
open Cycling

variable {k : ℕ} (p : Table k)

def liftFrequency (x : Valuation Classes) : Valuation (Labels k) :=
  Sum.elim (fun s => mass p * x s) (weight p)

def liftJoint (q : Pair Classes) : Pair (Labels k) :=
  (liftValues p q.1, liftFrequency p q.2)

def recover (q : Pair (Labels k)) : Pair Classes :=
  (left q.1, fun s => q.2 (.inl s) / mass p)

@[simp] theorem recover_lift (q : Pair Classes) : recover p (liftJoint p q) = q :=
  Prod.ext rfl (funext fun s => mul_div_cancel_left₀ (q.2 s) (mass_pos p).ne')

theorem liftJoint_injective : Function.Injective (liftJoint p) :=
  Function.LeftInverse.injective (recover_lift p)

theorem lift_sufficient (q : Pair Classes) :
    jointToSufficient (liftJoint p q) =
      (liftFrequency p q.2, Sum.elim (fun s => mass p * (jointToSufficient q).2 s)
        (fun j => weight p j * prize p j)) := by
  refine Prod.ext rfl (funext ?_)
  rintro (s | j)
  · exact mul_assoc (mass p) (q.2 s) (q.1 s)
  · rfl

theorem lift_propensity (v : Valuation Classes) (β : Sensitivity) :
    liftFrequency p (propensity (core p).tree β v) =
      propensity (enlarged p) β (liftValues p v) := by
  funext i
  cases i with
  | inl s => exact (propensity_left p β (liftValues p v) s).symm
  | inr j => exact (propensity_solo p β (liftValues p v) j).symm

theorem lift_mem {q : Pair Classes} (hq : q ∈ jointStateDomain Classes) :
    liftJoint p q ∈ jointStateDomain (Labels k) := by
  refine ⟨mem_univ _, ?_, ?_⟩
  · rintro (s | j)
    · exact mul_pos (mass_pos p) (hq.2.1 s)
    · exact weight_pos p j
  · change ∑ i, liftFrequency p q.2 i = 1
    rw [Fintype.sum_sum_type]
    simp only [liftFrequency, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hq.2.2, mul_one]
    exact mass_add_weights p

variable {p} {α : Type*} {F : Filter α} {Z : α → Pair (Labels k)}

/-- Precisely the asymptotic data needed from the independent coordinates. -/
structure ExtraLimits (p : Table k) (Z : α → Pair (Labels k)) (F : Filter α) : Prop where
  fraction : Tendsto (fun u => total (Z u).2) F (𝓝 (mass p))
  extra : ∀ j : Fin k, Tendsto (fun u => (Z u).2 (.inr j)) F (𝓝 (weight p j)) ∧
    Tendsto (fun u => (Z u).1 (.inr j)) F (𝓝 (prize p j))

namespace ExtraLimits

variable (h : ExtraLimits p Z F)
include h

theorem comp {ι : Type*} {l : Filter ι} {f : ι → α} (hf : Tendsto f l F) :
    ExtraLimits p (Z ∘ f) l :=
  ⟨h.fraction.comp hf, fun j => ⟨(h.extra j).1.comp hf, (h.extra j).2.comp hf⟩⟩

theorem project {q : Pair (Labels k)} (hq : Tendsto Z F (𝓝 q)) :
    Tendsto (projectJoint ∘ Z) F (𝓝 (recover p q)) := by
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mp hq.fst_nhds (.inl s)
  · exact tendsto_pi_nhds.mpr fun s =>
      (tendsto_pi_nhds.mp hq.snd_nhds (.inl s)).div h.fraction (mass_pos p).ne'

theorem lift {q : Pair Classes} (hq : Tendsto (projectJoint ∘ Z) F (𝓝 q)) :
    Tendsto Z F (𝓝 (liftJoint p q)) := by
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    rintro (s | j)
    · exact tendsto_pi_nhds.mp hq.fst_nhds s
    · exact (h.extra j).2
  · apply tendsto_pi_nhds.mpr
    rintro (s | j)
    · refine (h.fraction.mul (tendsto_pi_nhds.mp hq.snd_nhds s)).congr' ?_
      filter_upwards [h.fraction.eventually_const_lt (mass_pos p)] with u hu
      exact mul_div_cancel₀ _ hu.ne'
    · exact (h.extra j).1

omit h in
theorem discrete {z : ℕ → Pair (Labels k)} (hz : ExtraLimits p z atTop) :
    subsequentialLimits z = liftJoint p '' subsequentialLimits (projectJoint ∘ z) := by
  ext q
  constructor
  · rintro ⟨j,hj,hq⟩
    have hc := (hz.comp hj.tendsto_atTop).project hq
    exact ⟨recover p q, ⟨j,hj,hc⟩, tendsto_nhds_unique ((hz.comp hj.tendsto_atTop).lift hc) hq⟩
  · rintro ⟨r,⟨j,hj,hr⟩,rfl⟩
    exact ⟨j,hj,(hz.comp hj.tendsto_atTop).lift hr⟩

end ExtraLimits

variable {β : Sensitivity} {v : ℝ → Valuation (Labels k)} {z : ℝ → Pair (Labels k)}

theorem joint_extras (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) :
    ExtraLimits p z atTop :=
  ⟨total_limit hz, joint_extra_limits hz⟩

theorem normalized_lift_limit {v : α → Valuation (Labels k)}
    (he : ∀ j, Tendsto (fun t => v t (.inr j)) F (𝓝 (prize p j))) {w : Valuation Classes}
    (hc : Tendsto (left ∘ v) F (𝓝 w)) : Tendsto v F (𝓝 (liftValues p w)) := by
  apply tendsto_pi_nhds.mpr
  rintro (s | j)
  · exact tendsto_pi_nhds.mp hc s
  · exact he j

theorem normalized_limits (hv : IsNormalizedTrajectoryOn (enlarged p) β v (Ici 0)) :
    realTimeLimits v = liftValues p '' realTimeLimits (left ∘ v) := by
  ext q
  constructor
  · rintro ⟨u,hu,hq⟩
    have hc : Tendsto (left ∘ v ∘ u) atTop (𝓝 (left q)) :=
      tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mp hq (.inl s)
    exact ⟨left q, ⟨u,hu,hc⟩, tendsto_nhds_unique
      (normalized_lift_limit (fun j => (normalized_extra_limit hv j).comp hu) hc) hq⟩
  · rintro ⟨w,⟨u,hu,hw⟩,rfl⟩
    exact ⟨u,hu,normalized_lift_limit (v := v ∘ u)
      (fun j => (normalized_extra_limit hv j).comp hu) hw⟩

theorem core_lift_limit (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) {q : Pair Classes}
    (hc : Tendsto (coreTrajectory p z) atTop (𝓝 q)) :
    Tendsto z atTop (𝓝 (liftJoint p q)) := by
  apply (joint_extras hz).lift
  apply (hc.comp (clock_tendsto (mass_pos p) (total_pos (hz.1 (mem_Ici.mpr le_rfl)).2))).congr'
  exact (eventually_ge_atTop 0).mono fun _ ht => coreTrajectory_eq hz ht

theorem joint_limits (hz : IsJointTrajectoryOn (enlarged p) β z (Ici 0)) :
    realTimeLimits z = liftJoint p '' realTimeLimits (coreTrajectory p z) := by
  have ha := mass_pos p
  have hb := total_pos (hz.1 (mem_Ici.mpr le_rfl)).2
  have he := joint_extras hz
  ext q
  constructor
  · rintro ⟨u,hu,hq⟩
    have hc := (he.comp hu).project hq
    refine ⟨recover p q, ⟨_, (clock_tendsto ha hb).comp hu, hc.congr' ?_⟩,
      tendsto_nhds_unique ((he.comp hu).lift hc) hq⟩
    filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn
    exact (coreTrajectory_eq hz hn).symm
  · rintro ⟨r,⟨u,hu,hr⟩,rfl⟩
    have ht := (clock_tendsto hb ha).comp hu
    exact ⟨_, ht, (he.comp ht).lift hr⟩

end CQL.Embedding
