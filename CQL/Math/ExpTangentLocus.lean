module
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Logic.Equiv.List
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

/-!
## A common tangent to countably many zero loci

General auxiliary lemma for the alternative approach to December B.1(i).
The isolated zeros of each finite subsystem form a countable set. Off their
union a kernel of least dimension supplies a simultaneous nonzero direction.
No differentiability condition away from the point is needed.
-/

open Filter Set
open scoped Topology
namespace CQL.ExpTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def isolatedZeros {Y : Type*} [Zero Y] (g : E → Y) : Set E :=
  {u | g u = 0 ∧ ∀ᶠ v in 𝓝[≠] u, g v ≠ 0}

private theorem isolatedZeros_countable [FiniteDimensional ℝ E] {Y : Type*} [Zero Y]
    (g : E → Y) : (isolatedZeros g).Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  refine isDiscrete_iff_nhdsNE.mpr fun u hu => inf_principal_eq_bot.mpr ?_
  exact hu.2.mono fun _ hv hv' => hv hv'.1

private noncomputable def jointKer {I : Type*} (d : I → E →L[ℝ] ℝ) (s : Finset I) :
    Submodule ℝ E :=
  LinearMap.ker (ContinuousLinearMap.pi fun i : s => d i).toLinearMap

private theorem mem_jointKer {I : Type*} {d : I → E →L[ℝ] ℝ} {s : Finset I} {w : E} :
    w ∈ jointKer d s ↔ ∀ i ∈ s, d i w = 0 := by
  rw [jointKer, LinearMap.mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

/-- A finite family of constraints of minimal kernel dimension detects every constraint. -/
private theorem common_direction [FiniteDimensional ℝ E] {I : Type*}
    (d : I → E →L[ℝ] ℝ) (p : I → Prop)
    (h : ∀ s : Finset I, (∀ i ∈ s, p i) → jointKer d s ≠ ⊥) :
    ∃ w : E, w ≠ 0 ∧ ∀ i, p i → d i w = 0 := by
  classical
  let dims := {n : ℕ | ∃ s : Finset I, (∀ i ∈ s, p i) ∧ Module.finrank ℝ (jointKer d s) = n}
  have hd : dims.Nonempty := ⟨_, ∅, by simp, rfl⟩
  obtain ⟨s, hs, hdim⟩ := Nat.sInf_mem hd
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h s hs)
  refine ⟨w, hw0, fun i hi => ?_⟩
  have hins : ∀ j ∈ insert i s, p j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hs j hj
  have hle : jointKer d (insert i s) ≤ jointKer d s := by
    intro v hv
    exact mem_jointKer.mpr fun j hj => mem_jointKer.mp hv j (Finset.mem_insert_of_mem hj)
  have heq : jointKer d (insert i s) = jointKer d s :=
    Submodule.eq_of_le_of_finrank_le hle (hdim.le.trans (Nat.sInf_le ⟨_, hins, rfl⟩))
  exact mem_jointKer.mp (heq.symm ▸ hw : w ∈ jointKer d (insert i s)) i (Finset.mem_insert_self ..)

/-- Outside a countable exception, all members of a countable family which vanish
and are differentiable at the chosen point have a common nonzero tangent direction. -/
public theorem countable_zero_tangent_locus {ι : Type*} [Fintype ι]
    (F : Set ((ι → ℝ) → ℝ)) (hF : F.Countable) :
    ∃ A : Set (ι → ℝ), Aᶜ.Countable ∧
      ∀ u ∈ A, ∃ w : ι → ℝ, w ≠ 0 ∧
        ∀ f ∈ F, f u = 0 → DifferentiableAt ℝ f u → fderiv ℝ f u w = 0 := by
  let : Countable F := hF.to_subtype
  let g (s : Finset F) (v : ι → ℝ) (f : s) := f.val.val v
  let bad := ⋃ s : Finset F, isolatedZeros (g s)
  have hbad : bad.Countable := countable_iUnion fun s => isolatedZeros_countable (g s)
  refine ⟨badᶜ, by simpa only [compl_compl] using hbad, fun u hu => ?_⟩
  let d (f : F) := fderiv ℝ f.val u
  let p (f : F) := f.val u = 0 ∧ DifferentiableAt ℝ f.val u
  have hk : ∀ s : Finset F, (∀ f ∈ s, p f) → jointKer d s ≠ ⊥ := by
    intro s hs hker
    have hg : HasFDerivAt (g s) (ContinuousLinearMap.pi fun f : s => d f) u :=
      hasFDerivAt_pi.mpr fun f => (hs f f.property).2.hasFDerivAt
    obtain ⟨C, _, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
    exact hu (mem_iUnion.mpr ⟨s, funext fun f => (hs f f.property).1,
      hg.eventually_ne ⟨C, hC⟩⟩)
  obtain ⟨w, hw, hwd⟩ := common_direction d p hk
  exact ⟨w, hw, fun f hf hf0 hd => hwd ⟨f, hf⟩ ⟨hf0, hd⟩⟩

end CQL.ExpTangent
