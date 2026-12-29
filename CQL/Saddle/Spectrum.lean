module

public import CQL.Saddle.Simple
public import CQL.Saddle.Pair

/-!
# The single central characteristic root
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]

/-- Algebraic multiplicity one at zero, no further roots on the imaginary axis. -/
def SimpleCenter (r : Multiset ℂ) : Prop :=
  r.count 0 = 1 ∧ ∀ z ∈ r, z.re = 0 → z = 0

theorem Nonresonant.center [DecidableEq ι] {A : Blocks ι}
    (h : Nonresonant A) (hd : A.det = 0) :
    SimpleCenter (complexCharacteristicRoots A.toLin') :=
  ⟨h.count_zero hd, fun _ hz hr => h.axis hz hr⟩

theorem SimpleCenter.adjoin {r : Multiset ℂ} (h : SimpleCenter r) (n : ℕ) :
    SimpleCenter (r + Multiset.replicate n (-1)) := by
  constructor
  · rw [Multiset.count_add,h.1,Multiset.count_eq_zero.mpr,add_zero]
    simp [Multiset.mem_replicate]
  intro z hz hr
  rcases Multiset.mem_add.mp hz with hz | hz
  · exact h.2 _ hz hr
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hz
  simp at hr

end CQL.Saddle
