module

public import CQL.Ends.Branch

/-!
# The principal and paired analytic branches in December B.1(iii)

One list of disjoint sections on one final interval works for every
component. Labels are unique, with the positive branch written first
in each pair. The limit of the principal branch is the limit along
every sequence on the principal component escaping to high sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Direct Degree Folds Regularity ExpTangent Tail
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β B : Sensitivity} {U : Set (ℝ × Valuation S)}
    {f g : ℝ → Valuation S} {x y : Valuation S} {q r : ChoiceProfile T.support}
    {n : ℕ} {b : Fin n → ℝ → Valuation S} {a : Fin n → Valuation S}
    {p : Fin n → ChoiceProfile T.support}

def PrincipalLimit (T : ReducedTree S) (x : Valuation S) (q : ChoiceProfile T.support) : Prop :=
  ∀ (t : ℕ → Sensitivity) (v : ℕ → Valuation S), Tendsto t atTop atTop →
    (∀ᶠ k in atTop, v k ∈ slices (principal T) (t k)) →
    Tendsto v atTop (𝓝 x) ∧ Tendsto (fun k => logitProfile T.support (t k) (v k)) atTop (𝓝 q)

structure PrincipalTail (T : ReducedTree S) (B : Sensitivity)
    (f : ℝ → Valuation S) (x : Valuation S) (q : ChoiceProfile T.support) : Prop where
  analytic : AnalyticOnNhd ℝ f (Ioi (B : ℝ))
  high : ∀ t > B, slices (principal T) t = {f t} ∧ equilibriumIndex T t (f t) = 1
  converges : Converges T (fun t => f t) x q
  limit : PrincipalLimit T x q

structure PairedTail (T : ReducedTree S) (U : Set (ℝ × Valuation S)) (B : Sensitivity)
    (f g : ℝ → Valuation S) (x y : Valuation S) (q r : ChoiceProfile T.support) : Prop where
  analytic : AnalyticOnNhd ℝ f (Ioi (B : ℝ)) ∧ AnalyticOnNhd ℝ g (Ioi (B : ℝ))
  high : ∀ t > B, f t ≠ g t ∧ slices U t = {f t,g t} ∧
    equilibriumIndex T t (f t) = 1 ∧ equilibriumIndex T t (g t) = -1
  converges : Converges T (fun t => f t) x q ∧ Converges T (fun t => g t) y r

structure Classification (T : ReducedTree S) (B : Sensitivity) {n : ℕ}
    (b : Fin n → ℝ → Valuation S) (a : Fin n → Valuation S)
    (p : Fin n → ChoiceProfile T.support) : Prop where
  last : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)
  sections : Sections T (Ioi (B : ℝ)) b
  converges : ∀ i, Converges T (fun t => b i t) (a i) (p i)
  principal : ∃! i, PrincipalTail T B (b i) (a i) (p i)
  other : ∀ U, Component T U → U ≠ Degree.principal T → ¬ Bornology.IsBounded U →
    ∃! ij : Fin n × Fin n, ij.1 ≠ ij.2 ∧
      PairedTail T U B (b ij.1) (b ij.2) (a ij.1) (a ij.2) (p ij.1) (p ij.2)

private theorem principal_limit
    (hs : ∀ t > B, slices (principal T) t = {f t} ∧ equilibriumIndex T t (f t) = 1)
    (hc : Converges T (fun t => f t) x q) : PrincipalLimit T x q := by
  intro t v ht hv
  have he : ∀ᶠ k in atTop, f (t k) = v k := by
    filter_upwards [ht.eventually (eventually_gt_atTop B),hv] with k hk hk'
    rw [(hs _ hk).1,mem_singleton_iff] at hk'
    exact hk'.symm
  refine ⟨(hc.1.comp ht).congr' he,(hc.2.1.comp ht).congr' ?_⟩
  exact he.mono fun k h => congrArg (logitProfile T.support (t k)) h

/-- The asserted limit pair is uniquely determined by the component, including
the menu-choice coordinates even at classes with zero limiting frequency. -/
theorem PrincipalTail.unique (h : PrincipalTail T B f x q) (hl : PrincipalLimit T y r) :
    y = x ∧ r = q := by
  let t (k : ℕ) := (k : Sensitivity)
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop
  have hv : ∀ᶠ k in atTop, f (t k) ∈ slices (principal T) (t k) := by
    filter_upwards [ht.eventually (eventually_gt_atTop B)] with k hk
    rw [(h.high _ hk).1]
    exact mem_singleton _
  obtain ⟨hy,hr⟩ := hl t _ ht hv
  exact ⟨tendsto_nhds_unique hy (h.converges.1.comp ht),
    tendsto_nhds_unique hr (h.converges.2.1.comp ht)⟩

theorem PairedTail.points (h : PairedTail T U B f g x y q r) (ht : B < β) :
    f β ∈ slices U β ∧ g β ∈ slices U β := by
  rw [(h.high β ht).2.1]
  exact ⟨Or.inl rfl,Or.inr rfl⟩

variable (hm : MorseGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ))
    (hs : Sections T (Ioi (B : ℝ)) b)
    (hc : ∀ i, Converges T (fun t : Sensitivity => b i t) (a i) (p i))

include hm hb hs hc in
theorem principal_tail : ∃! i, PrincipalTail T B (b i) (a i) (p i) := by
  obtain ⟨t,ht⟩ := exists_gt B
  obtain ⟨v,hv,_⟩ := principal_slice hm hb ht
  have hu := principal_is_component T
  have hv' : v ∈ slices (principal T) t := by rw [hv]; exact mem_singleton _
  obtain ⟨i,rfl⟩ := (hs.2 t ht).2.symm.subset (hu.equilibrium hv')
  have high (γ : Sensitivity) (hγ : B < γ) :
      slices (principal T) γ = {b i γ} ∧ equilibriumIndex T γ (b i γ) = 1 := by
    obtain ⟨w,hw,hi⟩ := principal_slice hm hb hγ
    have he := (selection hs i).component hu ht hγ hv'
    rw [hw,mem_singleton_iff] at he
    exact he.symm ▸ (And.intro hw hi)
  refine ⟨i,⟨hs.1 i,high,hc i,principal_limit high (hc i)⟩,?_⟩
  intro j hj
  exact (hs.2 t ht).1 (singleton_eq_singleton_iff.mp
    ((hj.high t ht).1.symm.trans (high t ht).1))

include hm hb hs hc in
theorem Component.paired_tail (hu : Component T U) (ho : U ≠ principal T)
    (hn : ¬ Bornology.IsBounded U) :
    ∃! ij : Fin n × Fin n, ij.1 ≠ ij.2 ∧
      PairedTail T U B (b ij.1) (b ij.2) (a ij.1) (a ij.2) (p ij.1) (p ij.2) := by
  obtain ⟨t,ht⟩ := exists_gt B
  obtain ⟨v,w,hne,he,hv,hw⟩ := hu.other_slice hm hb ht ho ((hu.high_iff hs ht).mpr hn)
  have hv' : v ∈ slices U t := by rw [he]; exact Or.inl rfl
  have hw' : w ∈ slices U t := by rw [he]; exact Or.inr rfl
  obtain ⟨i,rfl⟩ := (hs.2 t ht).2.symm.subset (hu.equilibrium hv')
  obtain ⟨j,rfl⟩ := (hs.2 t ht).2.symm.subset (hu.equilibrium hw')
  have hij : i ≠ j := fun e => hne (congrArg (fun k => b k t) e)
  refine ⟨(i,j),⟨hij,⟨⟨hs.1 i,hs.1 j⟩,?_,hc i,hc j⟩⟩,?_⟩
  · intro γ hγ
    have hi := (selection hs i).component hu ht hγ hv'
    have hj := (selection hs j).component hu ht hγ hw'
    have hne' := (hs.2 γ hγ).1.ne hij
    exact ⟨hne',hu.pair hm hb hγ hi hj hne',
      ((selection hs i).index hb le_rfl hγ ht).trans hv,
      ((selection hs j).index hb le_rfl hγ ht).trans hw⟩
  rintro ⟨k,l⟩ ⟨_,hkl⟩
  obtain ⟨hk,hl⟩ := hkl.points ht
  obtain ⟨_,_,hk',hl'⟩ := hkl.high _ ht
  exact Prod.ext ((hs.2 t ht).1 (hu.unique_positive hm hb ht hk hv' hk' hv))
    ((hs.2 t ht).1 (hu.unique_negative hm hb ht hl hw' hl' hw))

include hm hb hs hc in
theorem classify : Classification T B b a p :=
  ⟨hb,hs,hc,principal_tail hm hb hs hc,fun _ hu => hu.paired_tail hm hb hs hc⟩

def Tails (T : ReducedTree S) : Prop :=
  ∃ (B : Sensitivity) (n : ℕ), 0 < n ∧ ∃ (b : Fin n → ℝ → Valuation S)
    (a : Fin n → Valuation S) (p : Fin n → ChoiceProfile T.support),
    Classification T B b a p

theorem tails (h : MorseGraph T) : Tails T := by
  obtain ⟨B,hB,n,hn,b,a,p,hs,hc,_⟩ := high_branches T
  exact ⟨B,n,hn,b,a,p,classify h hB hs hc⟩

end CQL.Ends
