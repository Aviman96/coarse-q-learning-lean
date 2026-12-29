module

public import CQL.Degree.ComponentDegree
public import CQL.Direct.GraphDimension

/-!
# Connected components of the finite-sensitivity graph

The graph is closed in the manuscript coordinates, including the zero
endpoint. Its finitely many components are relatively open, so a slice
can be followed using the comparison theorem.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set Filter Direct
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem graph_closed : IsClosed (equilibriumGraph T) := by
  have hc : Continuous (fun z : ℝ × Valuation S => (z.2,z.1.toNNReal)) :=
    continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst)
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_sveGraph T).preimage hc)

theorem component_near (x : ℝ × Valuation S) :
    ∀ᶠ z in 𝓝 x, z ∈ equilibriumGraph T →
      connectedComponentIn (equilibriumGraph T) z =
        connectedComponentIn (equilibriumGraph T) x := by
  let G := equilibriumGraph T
  have hf : (connectedComponentIn G '' G).Finite := (finite_components T).1
  have he : ∀ᶠ z in 𝓝 x, ∀ U ∈ connectedComponentIn G '' G, z ∈ U → x ∈ U := by
    refine (eventually_all_finite hf).mpr ?_
    rintro U ⟨y,hy,rfl⟩
    by_cases h : x ∈ connectedComponentIn G y
    · exact .of_forall fun _ _ => h
    have hc : IsClosed (connectedComponentIn G y) := by
      rw [connectedComponentIn_eq_image hy]
      exact (graph_closed T).isClosedMap_subtype_val _ isClosed_connectedComponent
    filter_upwards [hc.isOpen_compl.mem_nhds h] with z hz hu
    exact (hz hu).elim
  filter_upwards [he] with z hz hu
  exact connectedComponentIn_eq (hz _ ⟨z,hu,rfl⟩ (mem_connectedComponentIn hu))

def slices (U : Set (ℝ × Valuation S)) (β : Sensitivity) : Set (Valuation S) :=
  {p | ((β : ℝ),p) ∈ U}

def principal : Set (ℝ × Valuation S) :=
  connectedComponentIn (equilibriumGraph T) (0,assessment T 0 0)

theorem graph_point {β : Sensitivity} {p : Valuation S} (h : IsSVE T β p) :
    ((β : ℝ),p) ∈ equilibriumGraph T := by
  exact ⟨β.coe_nonneg,by simpa using h⟩

theorem component_label {U : Set (ℝ × Valuation S)}
    (hU : U ∈ connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T) :
    Label T (slices U) := by
  obtain ⟨u,_,rfl⟩ := hU
  intro β p hp
  have hc : Continuous (fun z : Sensitivity × Valuation S => ((z.1 : ℝ),z.2)) :=
    (NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(hc.tendsto (β,p)).eventually (component_near T _)] with z hz hv
  have he := hz (graph_point T hv)
  change connectedComponentIn _ ((z.1 : ℝ),z.2) = connectedComponentIn _ ((β : ℝ),p) at he
  change ((z.1 : ℝ),z.2) ∈ connectedComponentIn _ u ↔ ((β : ℝ),p) ∈ connectedComponentIn _ u
  constructor
  · intro hm
    rw [connectedComponentIn_eq hm,he]
    exact mem_connectedComponentIn (graph_point T hp)
  · intro hm
    rw [connectedComponentIn_eq hm,← he]
    exact mem_connectedComponentIn (graph_point T hv)

end CQL.Degree
