module

public import CQL.Embedding.Fields
public import CQL.Embedding.Observations
public import CQL.Embedding.Calendar

/-!
# Core dates of the objective process

December 24, lines 5555–5559. A chosen incidence records whether the
physical menu was one of the original three, and identifies the original
incidence on those dates.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
namespace CQL.Embedding
open Cycling Probability

abbrev OriginalCell := Incidence support
abbrev Cell (k : ℕ) := Incidence (fixed k)

scoped instance : Nonempty OriginalCell := ⟨⟨Robust.rowAB,0,by decide⟩⟩

variable {k : ℕ}

theorem leftCell_injective : Function.Injective (leftCell k) := by
  rintro ⟨ω,⟨s,hs⟩⟩ ⟨ν,⟨r,hr⟩⟩ h
  have he : ω = ν := Sum.inl.inj ((rowEquiv k).injective (congrArg Sigma.fst h))
  have he' : s = r := Sum.inl.inj (congrArg (fun i : Cell k => i.2.val) h)
  subst ν r
  rfl

theorem cell_cases (i : Cell k) : (∃ j, i = leftCell k j) ∨ ∃ j, i = soloCell j := by
  rcases i with ⟨m,⟨s,hs⟩⟩
  obtain ⟨ω | j, rfl⟩ := (rowEquiv k).surjective m
  · change s ∈ ω.val.map (original k) at hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
    exact Or.inl ⟨⟨ω,⟨a,ha⟩⟩, rfl⟩
  · change s ∈ ({Sum.inr j} : Finset (Labels k)) at hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact Or.inr ⟨j,rfl⟩

theorem leftRow_ne_solo (ω : Menu support) (j : Fin k) : leftRow k ω ≠ solo j :=
  fun h => Sum.inl_ne_inr ((rowEquiv k).injective h)

def mark (i : Cell k) : Option OriginalCell :=
  Function.extend (leftCell k) some (fun _ => none) i

@[simp] theorem mark_left (j : OriginalCell) : mark (leftCell k j) = some j :=
  leftCell_injective.extend_apply _ _ _

@[simp] theorem mark_solo (j : Fin k) : mark (soloCell j) = none := by
  have hn : ¬∃ i, leftCell k i = soloCell j :=
    fun ⟨i,h⟩ => leftRow_ne_solo i.1 j (congrArg Sigma.fst h)
  simp [mark, Function.extend, hn]

theorem mark_iff {i : Cell k} {j : OriginalCell} : mark i = some j ↔ i = leftCell k j := by
  rcases cell_cases i with ⟨l,rfl⟩ | ⟨l,rfl⟩
  · rw [mark_left, Option.some.injEq, leftCell_injective.eq_iff]
  · exact ⟨fun h => by rw [mark_solo] at h; contradiction,
      fun h => (leftRow_ne_solo j.1 l (congrArg Sigma.fst h.symm)).elim⟩

abbrev PhysicalDraws (Ω : Type*) (k : ℕ) := Draws Ω (Cell k) (Labels k)

def corePrior (κ : Prior (Labels k)) : Prior Classes :=
  ⟨left κ.val, fun _ => κ.property _⟩

variable {Ω : Type*} (p : Table k) (X : PhysicalDraws Ω k)

def coreMenus : Set (PhysicalMenu (Cell k)) :=
  {ψ | ∃ ω, ψ = Objective.row (enlarged p) (leftRow k ω)}

@[simp] theorem mem_coreMenus (ω : Menu support) :
    Objective.row (enlarged p) (leftRow k ω) ∈ coreMenus p := ⟨ω,rfl⟩

@[simp] theorem notMem_coreMenus (j : Fin k) :
    Objective.row (enlarged p) (solo j) ∉ coreMenus p :=
  fun ⟨ω,h⟩ => leftRow_ne_solo ω j ((Objective.row_injective _ h).symm)

theorem mark_isSome (i : Cell k) :
    (mark i).isSome ↔ Objective.row (enlarged p) i.1 ∈ coreMenus p := by
  rcases cell_cases i with ⟨l,rfl⟩ | ⟨l,rfl⟩
  · rw [mark_left]
    exact iff_of_true rfl (mem_coreMenus p l.1)
  · rw [mark_solo]
    exact iff_of_false (by decide) (notMem_coreMenus p l)

/-- The retained date n starts after exactly n prior original observations. -/
def coreCount := Calendar.before mark X.arm

def coreCells := Calendar.retained mark X.arm

def coreDraws : Draws Ω OriginalCell Classes := Objective.coded (core p).tree (coreCells X)

variable {p X} {x : Ω}

theorem date_is_core (hx : Objective.Explained (enlarged p) X x) (t : ℕ) :
    (mark (X.arm t x)).isSome ↔ X.menu t x ∈ coreMenus p := by
  rw [(hx t).1]
  exact mark_isSome p _

theorem coreCount_succ (X : PhysicalDraws Ω k) (t : ℕ) (x : Ω) :
    coreCount X (t+1) x = coreCount X t x + if (mark (X.arm t x)).isSome then 1 else 0 :=
  Calendar.count_succ _ _ _

theorem coreCells_eq {t : ℕ} {i : OriginalCell} (h : X.arm t x = leftCell k i) :
    coreCells X (coreCount X t x) x = i :=
  Calendar.read_current (x := fun u => X.arm u x) (t := t) (mark_iff.mpr h)

end CQL.Embedding
