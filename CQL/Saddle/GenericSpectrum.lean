module

public import CQL.Saddle.Transfer
public import CQL.Saddle.JointGeneric
public import CQL.Critical.GenericCritical

/-!
# Simultaneous generic critical graph and spectral conditions

Both null sets use the same chosen mass chart. No connectivity
assumption is needed for either spectral conclusion.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity

structure SpectralGraph (T : ReducedTree S) : Prop where
  graph : GenericGraph T
  passes : Passes (equation T)
  normalized : ∀ {β v}, IsSVE T β v → ¬ RegularAt T β v →
    SimpleCenter (complexCharacteristicRoots (normalizedJacobian T β v))
  joint : ∀ {β v}, IsSVE T β v → ¬ RegularAt T β v →
    SimpleCenter (complexCharacteristicRoots (jointTangentJacobian T β v))

theorem spectral_graph (g : GenericGraph T) (h : Passes (equation T)) :
    SpectralGraph T :=
  ⟨g,h,fun hv hs => h.normalized hv hs,fun hv hs => h.joint hv hs⟩

theorem fixed_spectrum (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, SpectralGraph ⟨H,table m π⟩ := by
  obtain ⟨U,hU,hV,h⟩ := fixed_graph m
  refine ⟨U ∩ safeSection m,inter_mem hU (safeSection_residual m),?_,fun π hπ =>
    spectral_graph (h π hπ.1) hπ.2⟩
  rw [compl_inter]
  exact measure_union_null hV (ae_iff.mp (safeSection_ae m volume))

theorem joint_spectrum (H : MenuSupport S) :
    Generically (fun p : Parameters H => SpectralGraph ⟨H,p⟩) := by
  obtain ⟨U,hU,⟨base,hV⟩,h⟩ := joint_graph H
  refine ⟨U ∩ safeSet H,inter_mem hU (safe_residual H),⟨base,?_⟩,fun p hp =>
    spectral_graph (h p hp.1) hp.2⟩
  rw [compl_inter,image_union]
  exact measure_union_null hV (safe_null H base)

end CQL.Saddle
