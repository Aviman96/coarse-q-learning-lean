module

public import CQL.Core.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic binary comparisons, with optional singletons and a ternary menu

December 24, Appendix E.11, (E.27) and the first part of the common
calculation for E.7–E.8, lines 5873–5950, physical PDF p. 104.
The class order is A, B, C throughout.
-/

@[expose] public section
noncomputable section

namespace CQL.ExtraCycle

abbrev AB : Finset (Fin 3) := {0, 1}
abbrev BC : Finset (Fin 3) := {1, 2}
abbrev AC : Finset (Fin 3) := {0, 2}
abbrev ABC : Finset (Fin 3) := Finset.univ

/-- Per-menu masses of the three types. A zero-mass type will be omitted. -/
structure Law where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  total : 3 * a + 3 * b + c = 1

variable (p : Law)

/-- Total array of masses including the empty and unsupported menus. -/
def weight (ω : Finset (Fin 3)) : ℝ :=
  if ω.card = 2 then p.a else if ω.card = 1 then p.b else if ω.card = 3 then p.c else 0

theorem weight_nonneg (ω : Finset (Fin 3)) : 0 ≤ weight p ω := by
  unfold weight
  split_ifs <;> first | exact p.ha | exact p.hb | exact p.hc | exact le_rfl

private theorem all_sets : (Finset.univ : Finset (Finset (Fin 3))) =
    {AB, BC, AC, {0}, {1}, {2}, ABC, ∅} := by decide

private theorem weighted_sum (F : Finset (Fin 3) → ℝ) :
    ∑ ω, weight p ω * F ω =
      p.a * (F AB + F BC + F AC) + p.b * (F {0} + F {1} + F {2}) + p.c * F ABC := by
  rw [all_sets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num [weight, show AB.card = 2 by decide, show BC.card = 2 by decide,
    show AC.card = 2 by decide, show ABC.card = 3 by decide]
  ring

private theorem covers (s : Fin 3) : ∃ ω : Finset (Fin 3), 0 < weight p ω ∧ s ∈ ω := by
  by_cases hb : 0 < p.b
  · exact ⟨{s}, by simpa [weight] using hb, by simp⟩
  by_cases hc : 0 < p.c
  · exact ⟨ABC, by simpa [weight, ABC] using hc, Finset.mem_univ _⟩
  have ha : 0 < p.a := by linarith [p.total]
  have h : ∀ i : Fin 3, ∃ ω : Finset (Fin 3), ω.card = 2 ∧ i ∈ ω := by decide
  obtain ⟨ω, hω, hi⟩ := h s
  exact ⟨ω, by simpa [weight, hω] using ha, hi⟩

def support : MenuSupport (Fin 3) where
  menus := Finset.univ.filter (fun ω => 0 < weight p ω)
  support_ne := by
    obtain ⟨ω,hω,_⟩ := covers p 0
    exact ⟨ω, by simp [hω]⟩
  menu_ne := by
    intro ω hω
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    have h := (Finset.mem_filter.mp hω).2
    simp [weight] at h
  covers := by
    intro s
    obtain ⟨ω,hω,hs⟩ := covers p s
    exact ⟨ω, by simp [hω], hs⟩

theorem mem_support (ω : Finset (Fin 3)) : ω ∈ (support p).menus ↔ 0 < weight p ω := by
  simp [support]

theorem sum_support (F : Finset (Fin 3) → ℝ) :
    ∑ ω : Menu (support p), weight p ω.val * F ω.val =
      p.a * (F AB + F BC + F AC) + p.b * (F {0} + F {1} + F {2}) + p.c * F ABC := by
  rw [← weighted_sum, ← Finset.sum_subtype (support p).menus (fun _ => Iff.rfl)
    (fun ω => weight p ω * F ω)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro ω _ hω
  rw [mem_support] at hω
  rw [le_antisymm (not_lt.mp hω) (weight_nonneg p ω), zero_mul]

/-- Class payoffs on available incidences. The values outside incidences are discarded. -/
def prize (z h : ℝ) (ω : Finset (Fin 3)) (s : Fin 3) : ℝ :=
  if ω.card = 1 then z else if ω.card = 3 then h else
    if ω = AB then (if s = 0 then -1 else 1) else
    if ω = BC then (if s = 1 then -1 else 1) else (if s = 2 then -1 else 1)

variable (z h : ℝ)

def tree : ReducedTree (Fin 3) where
  support := support p
  parameters := {
    mass := fun ω => weight p ω.val
    mass_pos := fun ω => (mem_support p _).mp ω.property
    sum_mass := by
      have hw := sum_support p (fun _ => 1)
      simp only [mul_one] at hw
      rw [hw]
      linarith [p.total]
    payoff := restrictIncidences (support p) (prize z h) }

theorem mass0_tree (ω : Finset (Fin 3)) : mass0 (tree p z h) ω = weight p ω := by
  by_cases hω : ω ∈ (support p).menus
  · rw [mass0_of_mem (tree p z h) hω]
    rfl
  · rw [mass0_of_notMem (tree p z h) hω]
    rw [mem_support] at hω
    exact le_antisymm (weight_nonneg p ω) (not_lt.mp hω)

theorem payoff_tree {ω : Finset (Fin 3)} {s : Fin 3} (hω : ω ∈ (support p).menus)
    (hs : s ∈ ω) : payoff0 (tree p z h) ω s = prize z h ω s :=
  payoff0_of_mem _ hω hs

def singletonLaw : Law := ⟨1/6, 1/6, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
def ternaryLaw : Law := ⟨1/4, 0, 1/4, by norm_num, by norm_num, by norm_num, by norm_num⟩

def singletonSupport := support singletonLaw
def ternarySupport := support ternaryLaw

/-- E.7. The ternary payoff is unused. -/
def singletonTree (z : ℝ) := tree singletonLaw z 0

/-- E.8. The singleton payoff is unused. -/
def ternaryTree (h : ℝ) := tree ternaryLaw 0 h

theorem singleton_support :
    singletonSupport.menus = {AB, BC, AC, {0}, {1}, {2}} := by
  ext ω
  rw [singletonSupport, mem_support]
  have hω := Finset.mem_univ ω
  rw [all_sets] at hω
  simp only [Finset.mem_insert, Finset.mem_singleton] at hω
  rcases hω with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [weight, singletonLaw, AB, BC, AC, ABC] <;> decide

theorem ternary_support : ternarySupport.menus = {AB, BC, AC, ABC} := by
  ext ω
  rw [ternarySupport, mem_support]
  have hω := Finset.mem_univ ω
  rw [all_sets] at hω
  simp only [Finset.mem_insert, Finset.mem_singleton] at hω
  rcases hω with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [weight, ternaryLaw, AB, BC, AC, ABC] <;> decide

theorem singleton_mass (ω : Menu singletonSupport) : (singletonTree z).parameters.mass ω = 1/6 := by
  rcases ω with ⟨ω, hω⟩
  rw [singleton_support] at hω
  change weight singletonLaw ω = _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hω
  rcases hω with e|e|e|e|e|e <;> rw [e] <;> norm_num [weight, singletonLaw, AB, BC, AC]

theorem ternary_mass (ω : Menu ternarySupport) : (ternaryTree h).parameters.mass ω = 1/4 := by
  rcases ω with ⟨ω, hω⟩
  rw [ternary_support] at hω
  change weight ternaryLaw ω = _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hω
  rcases hω with e|e|e|e <;> rw [e] <;> norm_num [weight, ternaryLaw, AB, BC, AC, ABC]

end CQL.ExtraCycle
