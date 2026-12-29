module

public import CQL.Core.ObjectiveBenchmarks
public import CQL.Prominence.Trees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Proposition G.1, physical pp. 104–105. The objective alternatives are the
state-specific brand products, a competitor and an outside good. A uniform
state and its stationary promotion coin determine the physical menu. -/

@[expose] public section
noncomputable section
namespace CQL.Prominence.Physical
variable {J : ℕ}

abbrev Alternative (J : ℕ) := Fin J ⊕ Fin 2

def classOf : Alternative J → Fin 3 := Sum.elim (fun _ => 0) Fin.succ

def utility (M : Market J) : Alternative J → ℝ :=
  Sum.elim M.product fun i => if i = 0 then M.competitor else M.outside

def promoted (i : Fin J) : PhysicalMenu (Alternative J) := ⟨{.inl i, .inr 1},by simp⟩

def competitive (i : Fin J) : PhysicalMenu (Alternative J) := ⟨{.inl i,.inr 0,.inr 1},by simp⟩

theorem promoted_image (i : Fin J) : (promoted i).val.image classOf = promotedMenu := by
  simp [promoted,classOf,promotedMenu]

theorem competitive_image (i : Fin J) : (competitive i).val.image classOf = Finset.univ := by
  ext j; fin_cases j <;> simp [competitive,classOf]

def menuMass (τ : Rule J) (ψ : PhysicalMenu (Alternative J)) : ℝ :=
  mean fun i => (if ψ = promoted i then (τ i : ℝ) else 0) +
    (if ψ = competitive i then 1-(τ i : ℝ) else 0)

theorem menuMass_nonneg (τ : Rule J) (ψ : PhysicalMenu (Alternative J)) : 0 ≤ menuMass τ ψ := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (ite_nonneg (τ i).property.1 le_rfl) (ite_nonneg (sub_nonneg.mpr (τ i).property.2) le_rfl)

/-- Integration over every physical menu equals a uniform average of the two
state-specific rows. Both ends of the promotion probability interval are allowed. -/
theorem sum_menuMass (τ : Rule J) (f : PhysicalMenu (Alternative J) → ℝ) :
    ∑ ψ, menuMass τ ψ*f ψ = mean fun i => (τ i:ℝ)*f (promoted i) + (1-(τ i:ℝ))*f (competitive i) := by
  unfold menuMass mean
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [add_mul,ite_mul,Finset.sum_add_distrib]

def market (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J)) :
    ObjectiveModel (Alternative J) (Fin 3) where
  classOf := classOf
  mass := menuMass τ
  mass_nonneg := menuMass_nonneg τ
  sum_mass := by simpa [mean_const M] using sum_menuMass τ (fun _ => 1)
  implementation := K
  mean := utility M

/-- A promoted state has mass τᵢ/J on its literal two-alternative physical
menu, and the unpromoted state has mass (1−τᵢ)/J on its three-alternative menu. -/
theorem menuMass_rows (τ : Rule J) (i : Fin J) :
    menuMass τ (promoted i) = (τ i:ℝ)/J ∧ menuMass τ (competitive i) = (1-(τ i:ℝ))/J := by
  have pp (j k : Fin J) : promoted j = promoted k ↔ j = k := by
    constructor
    · intro he
      have hm : Sum.inl j ∈ (promoted k).val := he ▸ (show Sum.inl j ∈ (promoted j).val by simp [promoted])
      simpa [promoted] using hm
    · rintro rfl; rfl
  have cc (j k : Fin J) : competitive j = competitive k ↔ j = k := by
    constructor
    · intro he
      have hm : Sum.inl j ∈ (competitive k).val := he ▸ (show Sum.inl j ∈ (competitive j).val by simp [competitive])
      simpa [competitive] using hm
    · rintro rfl; rfl
  have pc (j k : Fin J) : promoted j ≠ competitive k := fun he => promotedMenu_ne_univ
    ((promoted_image j).symm.trans ((congrArg (fun z : PhysicalMenu (Alternative J) => z.val.image classOf) he).trans (competitive_image k)))
  simp [menuMass,mean,pp,cc,pc,fun j k => (pc j k).symm]

/-- Each physical available class has a unique representative, so every fixed
within-class implementation gives the original alternative's expected utility. -/
private theorem mean_single {K : WithinClassKernel (@classOf J)} {u : Alternative J → ℝ}
    {ψ : PhysicalMenu (Alternative J)} {s : Fin 3} {a : Alternative J}
    (rep : representatives classOf ψ s = {a}) : physicalMean K u ψ s = u a := by
  have hi := K.sum_one ψ s ((representatives_nonempty_iff _ _ _).mp (rep ▸ Finset.singleton_nonempty _))
  simp [physicalMean,rep,show K.weight ψ s a = 1 by simpa [rep] using hi]

theorem utilities (M : Market J) (K : WithinClassKernel (@classOf J)) (i : Fin J) :
    physicalMean K (utility M) (promoted i) 0 = M.product i ∧
    physicalMean K (utility M) (promoted i) 2 = M.outside ∧
    physicalMean K (utility M) (competitive i) 0 = M.product i ∧
    physicalMean K (utility M) (competitive i) 1 = M.competitor ∧
    physicalMean K (utility M) (competitive i) 2 = M.outside := by
  have P₀ : representatives classOf (promoted i) 0 = {Sum.inl i} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [promoted,classOf]
    · fin_cases j <;> simp [promoted,classOf]
  have P₂ : representatives classOf (promoted i) 2 = {Sum.inr 1} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [promoted,classOf]
    · fin_cases j <;> simp [promoted,classOf]
  have C₀ : representatives classOf (competitive i) 0 = {Sum.inl i} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  have C₁ : representatives classOf (competitive i) 1 = {Sum.inr 0} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  have C₂ : representatives classOf (competitive i) 2 = {Sum.inr 1} := by
    apply Finset.ext
    intro a
    rw [representatives,Finset.mem_filter]
    rcases a with j | j
    · simp [competitive,classOf]
    · fin_cases j <;> simp [competitive,classOf]
  exact ⟨mean_single P₀,mean_single P₂,mean_single C₀,mean_single C₁,mean_single C₂⟩

variable (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J))

def rowMass (w : Finset (Fin 3)) :=
  (if w = promotedMenu then frequency τ else 0) + (if w = Finset.univ then 1-frequency τ else 0)

/-- Average over exactly the original physical menus producing the indicated
class row. The integrand may depend on the state and on its promotion status. -/
theorem raw_fiber (w : Finset (Fin 3)) (f : PhysicalMenu (Alternative J) → ℝ) :
    (∑ ψ : PhysicalMenu (Alternative J) with ψ.val.image classOf = w, menuMass τ ψ * f ψ) =
      (if w = promotedMenu then mean fun i => (τ i:ℝ)*f (promoted i) else 0) +
      (if w = Finset.univ then mean fun i => (1-(τ i:ℝ))*f (competitive i) else 0) := by
  rw [Finset.sum_filter]
  have term (ψ : PhysicalMenu (Alternative J)) :
      (if ψ.val.image classOf = w then menuMass τ ψ*f ψ else 0) = menuMass τ ψ*(if ψ.val.image classOf = w then f ψ else 0) := by split <;> simp_all
  simp_rw [term]
  rw [sum_menuMass]
  simp only [promoted_image,competitive_image,mean_add]
  simp only [eq_comm (a := w) (b := promotedMenu),eq_comm (a := w) (b := Finset.univ)]
  by_cases a : promotedMenu = w <;> by_cases b : Finset.univ = w <;> simp [a,b,mean]

include M in
theorem raw_mass (w : Finset (Fin 3)) :
    (∑ ψ : PhysicalMenu (Alternative J) with ψ.val.image classOf = w, menuMass τ ψ) = rowMass τ w := by
  simpa only [mul_one,rowMass,mean_complement M τ,frequency] using raw_fiber τ w (fun _ => 1)

theorem reduced_mass (w : Finset (market M τ K).ActiveClass) :
    mass0 (market M τ K).reducedTree w = rowMass τ ((market M τ K).originalMenu w) :=
  ((market M τ K).reduced_mass0_original w).trans (raw_mass M τ _)

end CQL.Prominence.Physical
