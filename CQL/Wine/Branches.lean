module

public import CQL.Wine.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exhaustion of the low-payoff equilibrium set

December 24, lines 3918–3933. Locations are strict, while uniqueness is
on the closed intervals. These fixed intervals cover [0,1] and permit
a compactness proof of continuity in the finite sensitivity parameter.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter Set
open scoped Topology

/-- Only the values on the high-sensitivity tail are used. -/
def pick (a b : ℝ) (β : Sensitivity) : ℝ :=
  Classical.epsilon (fun q => q ∈ Ioo a b ∧ Root 0 β q)

def chiantiShare := pick 0 (1/4)
def bordeauxShare := pick (1/2) 1
def saddleShare := pick (1/4) (1/2)

structure Located (β : Sensitivity) (a b q : ℝ) : Prop where
  mem : q ∈ Ioo a b
  root : Root 0 β q
  unique : ∀ r ∈ Icc a b, Root 0 β r → r = q

variable {β : Sensitivity}

private theorem pick_outer {a b : ℝ} (h : Large β) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : 0 < residual 0 β a ∧ residual 0 β b < 0)
    (ho : ∀ r ∈ Icc a b, Outer r) : Located β a b (pick a b β) := by
  have he : pick a b β ∈ Ioo a b ∧ Root 0 β (pick a b β) :=
    Classical.epsilon_spec (root_between ha hab hb (Or.inl hs))
  refine ⟨he.1, he.2, fun r hr hr' => ?_⟩
  apply (outer_strictAnti h ho).injOn hr (Ioo_subset_Icc_self he.1)
  exact ((root_iff _ _ _).1 hr').trans ((root_iff _ _ _).1 he.2).symm

theorem chianti_located (h : Large β) : Located β 0 (1/4) (chiantiShare β) :=
  pick_outer h le_rfl (by norm_num) (by norm_num)
    ⟨residual_zero _ _, (low_partition_signs h).1⟩ fun _ hr => Or.inl hr

theorem bordeaux_located (h : Large β) : Located β (1/2) 1 (bordeauxShare β) :=
  pick_outer h (by norm_num) (by norm_num) le_rfl
    ⟨(low_partition_signs h).2, residual_one _ _⟩ fun _ hr => Or.inr hr

theorem saddle_located (h : Large β) : Located β (1/4) (1/2) (saddleShare β) := by
  have he : saddleShare β ∈ Ioo (1/4) (1/2) ∧ Root 0 β (saddleShare β) :=
    Classical.epsilon_spec (root_between (by norm_num) (by norm_num) (by norm_num)
      (Or.inr (low_partition_signs h)))
  refine ⟨he.1, he.2, fun r hr hr' => ?_⟩
  apply (middle_strictMono h).injOn hr (Ioo_subset_Icc_self he.1)
  exact ((logResidual_zero hr'.mem).2 hr').trans ((logResidual_zero he.2.mem).2 he.2).symm

theorem low_shares (h : Large β) :
    chiantiShare β < saddleShare β ∧ saddleShare β < bordeauxShare β :=
  ⟨(chianti_located h).mem.2.trans (saddle_located h).mem.1,
    (saddle_located h).mem.2.trans (bordeaux_located h).mem.1⟩

theorem low_root_iff (h : Large β) (q : ℝ) :
    Root 0 β q ↔ q = chiantiShare β ∨ q = saddleShare β ∨ q = bordeauxShare β := by
  constructor
  · intro hr
    rcases le_total q (1/4) with hl | hl
    · exact Or.inl ((chianti_located h).unique q ⟨hr.mem.1.le,hl⟩ hr)
    rcases le_total q (1/2) with hu | hu
    · exact Or.inr (Or.inl ((saddle_located h).unique q ⟨hl,hu⟩ hr))
    · exact Or.inr (Or.inr ((bordeaux_located h).unique q ⟨hu,hr.mem.2.le⟩ hr))
  · rintro (rfl | rfl | rfl)
    · exact (chianti_located h).root
    · exact (saddle_located h).root
    · exact (bordeaux_located h).root

theorem root_closed {z x : ℝ} {b : ℕ → Sensitivity} {p : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 β)) (hp : Tendsto p atTop (𝓝 x))
    (hx : x ∈ Icc (0:ℝ) 1) (hr : ∀ᶠ n in atTop, Root z (b n) (p n)) : Root z β x := by
  have hg := (gap_derivative z hx).continuousAt.tendsto.comp hp
  have hβ : Tendsto (fun n => (b n:ℝ)) atTop (𝓝 (β:ℝ)) :=
    (continuous_subtype_val.tendsto β).comp hb
  have he := (Real.hasDerivAt_sigmoid _).continuousAt.tendsto.comp (hβ.mul hg)
  exact tendsto_nhds_unique_of_eventuallyEq he hp hr

theorem low_continuous {a b : ℝ} {p : Sensitivity → ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hp : ∀ β, Large β → Located β a b (p β)) :
    ContinuousOn (fun β => means 0 (p β)) {β | Large β} := by
  intro β h
  have ht : Tendsto p (𝓝[{β | Large β}] β) (𝓝 (p β)) := by
    apply tendsto_of_subseq_tendsto
    intro c hc
    have hl : ∀ᶠ n in atTop, Large (c n) := hc.eventually self_mem_nhdsWithin
    have hm : ∀ᶠ n in atTop, p (c n) ∈ Icc a b :=
      hl.mono fun n hn => Ioo_subset_Icc_self (hp _ hn).mem
    obtain ⟨r, hr, φ, hφ, hq⟩ := isCompact_Icc.tendsto_subseq' (x := p ∘ c) hm.frequently
    have hs := (hc.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
    have he := root_closed hs hq (Icc_subset_Icc ha hb hr)
      (hφ.tendsto_atTop.eventually (hl.mono fun _ hn => (hp _ hn).root))
    rw [(hp β h).unique r hr he] at hq
    exact ⟨φ,hq⟩
  exact (means_continuous 0 (Ioo_subset_Icc_self (hp β h).root.mem)).tendsto.comp ht

end CQL.Wine
