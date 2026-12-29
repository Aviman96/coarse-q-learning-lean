module

public import CQL.Core.ParameterSpace
public import CQL.Equilibrium.Elementary
public import CQL.Examples.IntermediateSingleton

/-!
# Uniform perturbation of a signed reward balance

For D.7 the reference comparisons involve arbitrary profiles, including
faces of each simplex. No smoothness or full-support assumption on the
profile is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.IntermediateSingleton
open Filter Set
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def atTable (p : Parameters H) : ReducedTree S := ⟨H,p⟩

theorem mass_cont (u : Menu H) : Continuous (fun p : Parameters H => p.mass u) :=
  (continuous_apply u).comp (continuous_subtype_val.comp (parametersHomeomorphProd H).continuous.fst)

theorem payoff_cont (u : Menu H) (s : S) :
    Continuous (fun p : Parameters H => payoff0 (atTable p) u.val s) := by
  by_cases hs : s ∈ u.val
  · simp only [atTable,payoff0,extendIncidences,dite_eq_left u.property,dite_eq_left hs]
    exact (continuous_apply _).comp (parametersHomeomorphProd H).continuous.snd
  · simp only [atTable,payoff0,extendIncidences,dite_eq_left u.property,dite_eq_right hs]
    exact continuous_const

def signed (p : Parameters H) (q : ChoiceProfile H) (s : S) (c : ℝ) :=
  profileRewardMass (atTable p) q s - c * selectionMass (atTable p) q s

theorem signed_cont (s : S) (c : ℝ) :
    Continuous (fun z : Parameters H × ChoiceProfile H => signed z.1 z.2 s c) := by
  have he (u : Menu H) : Continuous (fun z : Parameters H × ChoiceProfile H =>
      z.1.mass u * z.2.val u s) :=
    ((mass_cont u).comp continuous_fst).mul ((continuous_choiceProfile_entry u s).comp continuous_snd)
  have hr : Continuous (fun z : Parameters H × ChoiceProfile H =>
      ∑ u ∈ menusFor H s, (z.1.mass u * z.2.val u s) * payoff0 (atTable z.1) u.val s) := by
    apply continuous_finsetSum
    intro u _
    exact (he u).mul ((payoff_cont u s).comp continuous_fst)
  have hs : Continuous (fun z : Parameters H × ChoiceProfile H =>
      ∑ u ∈ menusFor H s, z.1.mass u * z.2.val u s) := by
    apply continuous_finsetSum
    intro u _
    exact he u
  exact hr.sub ((continuous_const (y := c)).mul hs)

set_option maxHeartbeats 800000 in
theorem perturb_signed (p : Parameters H) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p' in 𝓝 p, ∀ s : S, ∀ q : ChoiceProfile H,
      |signed p' q s c - signed p q s c| < ε := by
  apply eventually_all.mpr
  intro s
  let V := {z : Parameters H × ChoiceProfile H | |signed z.1 z.2 s c - signed p z.2 s c| < ε}
  have ho : IsOpen V :=
    isOpen_lt ((signed_cont s c).sub ((signed_cont s c).comp
      (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hsub : {p} ×ˢ (univ : Set (ChoiceProfile H)) ⊆ V := by
    rintro ⟨x,q⟩ ⟨hx,_⟩
    change x = p at hx
    simp [V,hx,he]
  obtain ⟨W,B,hW,_,hx,hB,hWB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hsub
  filter_upwards [hW.mem_nhds (hx (mem_singleton p))] with p' hp' q
  exact hWB (show (p',q) ∈ W ×ˢ B from ⟨hp',hB (mem_univ _)⟩)

theorem equilibrium_signed {p : Parameters H} {q : ChoiceProfile H} {v : Valuation S}
    (h : IsVE (atTable p) v q) (s : S) (c : ℝ) :
    signed p q s c = (v s - c) * selectionMass (atTable p) q s := by
  rw [signed,← h.2,sub_mul]

end CQL.IntermediateSingleton
