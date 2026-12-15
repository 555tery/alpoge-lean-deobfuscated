/- Reading edition
Defines reductions expressing one function as a signed-weight sum of another over
auxiliary variables, with monotonicity, composition, products, summation, powers and
associativity rules.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def Reduces (s a : ℕ) (f : (ι → F) → LaurentPoly) (g : (κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧ hasPlainSizeBound s L ∧
    (∀ x, IsSign (L x)) ∧ (∀ k, DependsOnOneCoord (r · k)) ∧ ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def GraphReduces (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → LaurentPoly) : Prop :=
  Reduces s a (fun x : ι ⊕ μ → F => indicator2 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def pair2 (f : (ι → F) → LaurentPoly) (g : (κ → F) → LaurentPoly) (x : ι ⊕ κ → F) : LaurentPoly :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def productCopies (Q : Type) [Fintype Q] (f : (ι → F) → LaurentPoly) (x : Q × ι → F) : LaurentPoly := ∏ q, f fun i => x (q, i)

lemma depends_on_one_coord_comp {f : (κ → F) → F} (hf : DependsOnOneCoord f) {r : (ι → F) → κ → F} (hr : ∀ k, DependsOnOneCoord (r · k)) :
    DependsOnOneCoord fun x => f (r x) := by
  obtain ⟨k, φ, e⟩ := hf
  simpa only [e] using (hr k).map φ

namespace Reduces
variable {f f' : (ι → F) → LaurentPoly} {g : (κ → F) → LaurentPoly} {g' : (κ' → F) → LaurentPoly}

lemma mono (H : Reduces s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : Reduces s' a' f g :=
  let ⟨A, i, L, r, c, p, o⟩ := H
  ⟨A, i, L, r, c.trans h2, of_size_le p h1, o⟩

lemma congr (H : Reduces s a f g) (e : ∀ x, f' x = f x) : Reduces s a f' g := by rwa [funext e]

lemma of_dist_le2 [IsEmpty κ] (H : hasPlainSizeBound s f) (hf : ∀ x, IsSign (f x)) (hg : ∀ y, g y = 1) : Reduces s 0 f g := by
  refine ⟨Empty, inferInstance, _, fun _ => isEmptyElim, by simp, reindex_vars H .inl, fun _ => hf _, isEmptyElim,
    fun x => ?_⟩
  simp [hg]

lemma comp (H : Reduces s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, DependsOnOneCoord (ρ · i)) :
    Reduces s a (fun x => f (ρ x)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  have hl : ∀ i, DependsOnOneCoord fun x : ι' ⊕ A → F => Sum.elim (ρ fun j => x (.inl j)) (fun j => x (.inr j)) i := by
    rintro (i | i)
    exacts [(hρ i).reindex2 Sum.inl, .coord3 _]
  exact ⟨A, _, _, _, c, p.comp hl, fun _ => sg _, fun k => depends_on_one_coord_comp (l k) hl, fun x => e _⟩

lemma target (H : Reduces s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, DependsOnOneCoord (ρ · k)) (e' : ∀ y, g y = g' (ρ y)) :
    Reduces s a f g' := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  exact ⟨A, _, L, fun x => ρ (r x), c, p, sg, fun k => depends_on_one_coord_comp (hρ k) l, fun x => by simp only [e, e']⟩

lemma mul (H : Reduces s a f g) (H' : Reduces s' a' f' g') :
    Reduces (s + s') (a + a') (fun x => f x * f' x) (pair2 g g') := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  obtain ⟨A', _, L', r', c', p', hPrimeSpec, l', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, _, fun x => Sum.elim (r fun i => x (i.map id .inl)) (r' fun i => x (i.map id .inr)),
    by rw [Fintype.card_sum]; omega, (reindex_vars p (Sum.map id .inl)).mul (reindex_vars p' (Sum.map id .inr)),
    fun _ => (sg _).mul (hPrimeSpec _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(l k).reindex2 _, (l' k).reindex2 _]
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inl i : ι ⊕ A ⊕ A')) = Sum.elim x u :=
    fun u v => by ext (_ | _) <;> rfl
  have e2 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Sum.map id .inr i : ι ⊕ A ⊕ A')) = Sum.elim x v :=
    fun u v => by ext (_ | _) <;> rfl
  rw [sum_sum_type_fun]
  simp only [e x, e' x, sum_mul_sum, e1, e2, pair2, Sum.elim_inl, Sum.elim_inr]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => mul_mul_mul_comm ..

lemma sum2 [Fintype μ] {f : (ι ⊕ μ → F) → LaurentPoly} (H : Reduces s a f g) :
    Reduces s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨μ ⊕ A, inferInstance, _, fun x => r fun i => x (Equiv.sumAssoc _ _ _ i), by rw [Fintype.card_sum]; omega,
    reindex_vars p (Equiv.sumAssoc _ _ _), fun _ => sg _, fun k => (l k).reindex2 _, fun x => ?_⟩
  have e1 : ∀ u v, (fun i => Sum.elim x (Sum.elim u v) (Equiv.sumAssoc ι μ A i)) = Sum.elim (Sum.elim x u) v :=
    fun u v => by ext ((_ | _) | _) <;> rfl
  rw [sum_sum_type_fun]
  simp only [e1, e]

lemma abelianProd (Q : Type) [Fintype Q] (H : Reduces s a f g) : Reduces (card Q * s) (card Q * a) (productCopies Q f)
    (productCopies Q g) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨Q × A, inferInstance, _, fun x k => r (fun i => x (i.map (k.1, ·) (k.1, ·))) k.2,
    by rw [Fintype.card_prod]; gcongr, prod_uniform fun q : Q => reindex_vars p (Sum.map (q, ·) (q, ·)),
    fun _ => IsSign.abelianProd fun _ => sg _, fun k => (l k.2).reindex2 _, fun x => ?_⟩
  have e1 : ∀ (u : Q × A → F) q, (fun i => Sum.elim x u (Sum.map (q, ·) (q, ·) i)) =
      Sum.elim (fun i => x (q, i)) fun i => u (q, i) := fun u q => by ext (_ | _) <;> rfl
  simp only [productCopies, e, e1, ← prod_mul_distrib, ← sum_prod_pi, ← sum_uncurry]

lemma lift_translation (T : ℕ) (H : Reduces s a f g) :
    ExactReduction s 0 a (fun x : BinaryVector T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, c, p, sg, l, e⟩ := H
  refine ⟨A, _, _, r, c, hasFamilySizeWithAdvice.compare_of_coordinate_dependence p, fun _ => IsSign.abelianProd fun _ =>
      sg _, l, fun x => ?_⟩
  simp only [e, ← prod_mul_distrib, ← sum_prod_pi]

lemma comp_extra_coord (H : Reduces s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, DependsOnOneCoord (ρ · i)) :
    Reduces (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : DependsOnOneCoord fun x : ι' ⊕ Unit → F => x (.inr ()) := .coord3 _
  have Z : Reduces 1 0 (fun x : ι' ⊕ Unit → F => indicator2 (x (.inr ()) = 0)) fun _ : Empty → F => 1 :=
    of_dist_le2 (atom_relation v v v fun a _ _ => a = 0) (fun _ => IsSign.indicator2 _) fun _ => rfl
  refine (((Z.mul (H.comp ρ hρ)).sum2.target (fun y k => y (.inr k)) (fun _ => .coord3 _) fun y => one_mul _).mono
    le_rfl (by simp)).congr fun x => ?_
  have e : ∀ b : Unit → F, b () = 0 ↔ b = 0 := fun b => ⟨fun h => funext fun _ => h, fun h => h ▸ rfl⟩
  simp only [Sum.elim_inr, e, sum_indicator_eq_mul_right]

lemma pair_assoc_left {ThirdIndex : Type} {g'' : (ThirdIndex → F) → LaurentPoly} (H : Reduces s a f (pair2 g (pair2 g' g''))) :
    Reduces s a f (pair2 (pair2 g g') g'') :=
  H.target (fun y k => y (Equiv.sumAssoc _ _ _ k)) (fun _ => .coord3 _) fun _ => (mul_assoc ..).symm

lemma product_copies_succ {r : ℕ} (H : Reduces s a f (pair2 g (productCopies (Fin r) g))) :
    Reduces s a f (productCopies (Fin (r + 1)) g) :=
  H.target (fun y k => y (Fin.cases (.inl k.2) (fun q => .inr (q, k.2)) k.1)) (fun _ => .coord3 _) fun y => by
    simp only [pair2, productCopies, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
end Reduces

lemma GraphReduces.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → LaurentPoly} {g : (κ → F) →
    LaurentPoly} {g' : (κ' → F) → LaurentPoly}
    (H : GraphReduces s a φ g) (H' : Reduces s' a' f g') :
    Reduces (s + s') (card μ + (a + a')) (fun x => f (φ x)) (pair2 g g') :=
  (Reduces.mul H (H'.comp (fun (x : ι ⊕ μ → F) k => x (.inr k)) fun _ => .coord3 _)).sum2.congr
    fun x => (sum_indicator_eq_mul_right (φ x) f).symm

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
