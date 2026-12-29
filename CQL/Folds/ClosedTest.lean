module

public import CQL.Folds.Embedding

/-!
# A countable intersection of open tests

Projection along the valuation and sensitivity variables takes place
inside each compact closed ball. No uniform bound on the singular
locations is used.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Set Metric
variable {S : Type*} [Fintype S] [DecidableEq S] (H : MenuSupport S)

def goodSet := {p : Parameters H | Good (equation ⟨H,p⟩)}

theorem good_isGδ : IsGδ (goodSet H) := by
  let Z := {x : Parameters H × Plane S | equation ⟨H,x.1⟩ x.2 = 0 ∧
    stateDet (equation ⟨H,x.1⟩) x.2 = 0 ∧ foldJacobian (equation ⟨H,x.1⟩) x.2 = 0}
  have closed : IsClosed Z := by
    have hc := test_continuous (H := H)
    simp only [Z,Set.ofPred_and]
    exact (isClosed_eq hc.fst continuous_const).inter
      ((isClosed_eq hc.snd.fst continuous_const).inter
        (isClosed_eq hc.snd.snd continuous_const))
  let C (n : ℕ) := {x : Parameters H × ↥(closedBall (0 : Plane S) n) | (x.1,x.2.val) ∈ Z}
  have hc (n : ℕ) : IsClosed (Prod.fst '' C n) := by
    let _ := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane S) (n : ℝ))
    apply isClosedMap_fst_of_compactSpace
    exact closed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have eq : goodSet H = ⋂ n : ℕ, (Prod.fst '' C n)ᶜ := by
    ext p
    rw [goodSet,Set.mem_ofPred_eq,mem_iInter]
    constructor
    · rintro hr n ⟨⟨q,v⟩,hv,rfl⟩
      exact hr _ hv.1 hv.2.1 hv.2.2
    · intro hg x h₀ h₁ h₂
      obtain ⟨n,h⟩ := exists_nat_gt ‖x‖
      have mem : x ∈ closedBall (0 : Plane S) (n : ℝ) := mem_closedBall_zero_iff.mpr h.le
      exact hg n ⟨⟨p,⟨x,mem⟩⟩,⟨h₀,h₁,h₂⟩,rfl⟩
  rw [eq]
  exact IsGδ.iInter_of_isOpen fun n => (hc n).isOpen_compl

end CQL.Folds
