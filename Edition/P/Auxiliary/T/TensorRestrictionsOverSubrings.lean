/- Reading edition
Defines tensor restriction by coordinate matrices over a rational subring and proves
composition, product, sum, reindexing, and coefficient preservation rules.
-/

module

public import P.Auxiliary.S.SigmaTensorComponentDecomposition

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
  {R : Subring ℚ}

def RestrictsOver (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = localApply A T

theorem restriction_iff_restrictsOver_top {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : RatRestricts S T ↔ RestrictsOver ⊤ S T :=
  ⟨fun ⟨A, hA⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext hA⟩, fun ⟨A, _, hA⟩ => ⟨A, congrFun hA⟩⟩

theorem int_restriction_iff_restrictsOver_bot {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : IntRestricts S T ↔ RestrictsOver ⊥ S T := by
  refine ⟨fun ⟨A, hA⟩ => ⟨_, fun _ _ _ => intCast_mem _ _, funext hA⟩, fun ⟨A, hAMem, hA⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (hAMem v x y)
  exact ⟨B, fun x => by simp only [hB, hA]⟩

theorem integral_iff_mem_bot {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) := by
  simp only [Integral, Subring.mem_bot, eq_comm]

theorem ite_mem_subring {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) : (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace RestrictsOver

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : RestrictsOver R S T)
    (h' : RestrictsOver R T U) : RestrictsOver R S U := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), localApply_comp A B U⟩

protected theorem sub2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ) (ha : ∀ v x, a v x ∈ R)
    (g : ∀ v, X v → Y v) (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : RestrictsOver R S T := by
  classical
  exact ⟨_, fun v x y => ite_mem_subring (ha v x) (zero_mem R), funext fun x => (h x).trans (localApply_functional a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : RestrictsOver R S T :=
  RestrictsOver.sub2 (fun _ _ => 1) (fun _ _ => one_mem R) g fun x => by rw [h, prod_const_one, one_mul]

theorem extend2 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : RestrictsOver R S T := by
  obtain ⟨A, hA, hS⟩ : RestrictsOver R S S := sub' (fun _ x => x) fun _ => rfl
  refine ⟨fun v x y => A v x (e v y), fun v x y => hA v x _, ?_⟩
  rw [← funext h, ← localApply_reindex A e he h0, ← hS]

protected theorem tensor2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : RestrictsOver R S T) (h' : RestrictsOver R S' T') :
    RestrictsOver R (tensor2 S S') (tensor2 T T') := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), tensor_localApply A B T T'⟩

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} (h : ∀ i, RestrictsOver R (S i) (T i)) :
    RestrictsOver R (bigTensor S) (bigTensor T) := by
  choose A hA hS using h
  refine ⟨fun v x y => ∏ i, A i v (x i) (y i), fun v x y => prod_mem fun i _ => hA i v (x i) (y i), ?_⟩
  rw [← bigTensor_localApply, ← funext hS]

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RestrictsOver R S T)
    (f : V → V') : RestrictsOver R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · subst hT
    refine ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, ?_⟩
    rw [localApply_zero]
    exact (localApply_zero (X := fun _ : V' => ∀ v, X v) (Y := fun _ : V' => ∀ v, Y v) _).symm
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => ite_mem_subring (hA _ _ _) (ite_mem_subring (one_mem R) (zero_mem R)),
    funext fun x => ?_⟩
  rw [localApply_eq_sum_range _ _ x (fun (y : ∀ v, Y v) v' v => if f v = v' then y v else y₀ v)]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    congr 1
    · refine prod_congr rfl fun v _ => ?_
      rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [hv'.symm]]
      simp
    · simp [push]
  · intro y y' hy
    funext v
    simpa using congrFun (congrFun hy (f v)) v
  · intro z hz _
    refine ⟨fun v => z (f v) v, funext fun v' => funext fun v => ?_⟩
    have hWitness := prod_ne_zero_iff.1 (hz v') v (mem_univ v)
    by_cases hf : f v = v'
    · simp [hf]
    · simp only [hf, ite_false, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hWitness ⊢
      exact hWitness.symm

theorem mem_hom_iff_intertwines {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RestrictsOver R S T) (hT : ∀ y,
    T y ∈ R) (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA v _ _) (hT y)

theorem sum_le_sigma {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (h : ∀ i, RestrictsOver R (S i) (T i)) :
    RestrictsOver R (∑ i, S i) (sigmaTensor T) := by
  choose A hA hS using h
  refine ⟨fun v x z => A z.1 v x z.2, fun v x z => hA _ _ _ _, ?_⟩
  rw [localApply_sigmaTensor]
  exact sum_congr rfl fun i _ => hS i

theorem directSum_const_restrictsOver [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    RestrictsOver R (sigmaTensor (X := fun _ : ι => Y) fun _ => T) (AuxiliaryTheory.tensor2 (diagonalIndicator (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  by_cases hz : ∀ u v, (z u).1 = (z v).1
  · obtain ⟨o⟩ := ‹Nonempty V›
    have : z = fun v => ⟨(z o).1, (z v).2⟩ := funext fun v => by rw [hz o v]
    rw [this, sigmaTensor_mk]
    simp [tensor2, diagonalIndicator]
  · have h0 : sigmaTensor (X := fun _ : ι => Y) (fun _ => T) z = 0 := by
      by_contra hNonzero
      obtain ⟨i, x, rfl⟩ := exists_mk_of_sigmaTensor_ne_zero hNonzero
      exact hz fun _ _ => rfl
    simp [h0, tensor2, diagonalIndicator, hz]

protected theorem sum2 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, RestrictsOver R (S i) T) : RestrictsOver R (∑ i,
        S i) (AuxiliaryTheory.tensor2 (diagonalIndicator (A := ι) univ) T) :=
  (sum_le_sigma (W := fun _ : ι => Y) h).trans (directSum_const_restrictsOver T)

theorem linear_combination2 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R) (G : A → (∀ v, X v) → ℚ) :
    RestrictsOver R (fun z => ∑ t, a (z u) t * G t z) (controlledTensor u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun z => hA.elim (z u).2⟩
    exact ⟨fun _ _ _ => 0, fun _ _ _ => zero_mem R, funext fun x => by simp [localApply]⟩
  refine ⟨fun v x y => if y.1 = x then (if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0) else 0,
    fun v x y => ite_mem_subring ?_ (zero_mem R), funext fun x => ?_⟩
  · split_ifs
    exacts [ha _ _, one_mem R, zero_mem R]
  rw [localApply_eq_sum_range _ _ x (fun (t : A) v => (x v, if v = u then t else t₀))]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v hWitness => by simp [hWitness]]
    simp [controlledTensor]
  · intro t t' h
    simpa using congrFun h u
  · intro y hy _
    refine ⟨(y u).2, funext fun v => ?_⟩
    have hWitness := hy v
    by_cases hu : v = u
    · subst hu
      ext <;> simp_all
    · ext <;> simp_all

end RestrictsOver

end AuxiliaryTheory
