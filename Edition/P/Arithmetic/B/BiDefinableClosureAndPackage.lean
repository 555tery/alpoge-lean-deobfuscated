/- Reading edition
Proves closure of complement-closed definable relations under function equality, negation,
conjunction, disjunction, and list or bounded quantification, proves finite-index
quantification for definable relations, and packages the definable-function closure
interface.
-/

import P.Arithmetic.D.DefinableFunctionClosure

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable RelationClosureStep

namespace FunctionClosureStep

variable {α β : Type} [Primcodable α] [Primcodable β] (D : DiophantineRelationClosure)
include D

theorem bidefinable_eq (correctness : SignedPolynomialCorrectness) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    IsDecidableDiophantine fun a x => φ a x = ψ a x := by
  have h2 := interp_tree_bool_choice D hφ hψ
  refine ⟨diophantine_congr (definable_exists_values D h2 (l := fun _ => [true, false]) (Computable.const _)
      (representable_aeval_eq_zero D correctness (X 3 - X 1))) fun a x => ?_,
    diophantine_congr (definable_exists_values D h2 (l := fun _ => [true, false]) (Computable.const _)
      (representable_aeval_ne_zero D correctness (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, mixRows_three, mixRows_one, sub_eq_zero]
    exact exists_bool_values_iff (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, mixRows_three, mixRows_one, sub_eq_zero]
    exact exists_bool_values_iff (G := fun u v => ¬ u = v)

omit D in
theorem bidefinable_not {R : α → (ℕ → ℂ) → Prop} (hR : IsDecidableDiophantine R) : IsDecidableDiophantine fun a x => ¬ R a x :=
  ⟨hR.2, diophantine_congr hR.1 fun _ _ => not_not.symm⟩

theorem bidefinable_and {R S : α → (ℕ → ℂ) → Prop} (hR : IsDecidableDiophantine R) (hS : IsDecidableDiophantine S) :
    IsDecidableDiophantine fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, diophantine_congr (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem bidefinable_or {R S : α → (ℕ → ℂ) → Prop} (hR : IsDecidableDiophantine R) (hS : IsDecidableDiophantine S) :
    IsDecidableDiophantine fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, diophantine_congr (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem bidefinable_list_quantifiers {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : IsDecidableDiophantine R) (hl : Computable l) :
    (IsDecidableDiophantine fun a x => ∀ b ∈ l a, R (a, b) x) ∧ IsDecidableDiophantine fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, diophantine_congr (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, diophantine_congr (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem bidefinable_bounded_quantifiers {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : IsDecidableDiophantine R) (hn : Computable n) :
    (IsDecidableDiophantine fun a x => ∀ i < n a, R (a, i) x) ∧ IsDecidableDiophantine fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := bidefinable_list_quantifiers D hR (Computable2.tailComplementSum.computable_list_range4 hn)
  exact ⟨⟨diophantine_congr h1.1 fun _ _ => by simp, diophantine_congr h1.2 fun _ _ => by simp⟩,
    ⟨diophantine_congr h2.1 fun _ _ => by simp, diophantine_congr h2.2 fun _ _ => by simp⟩⟩

theorem definable_fintype_quantifiers {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : IsComputableEnumeration2 e) (hR : IsDiophantineRel R) :
    (IsDiophantineRel fun a x => ∀ i, R (a, e a i) x) ∧ IsDiophantineRel fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, hMain3⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, hMain3]
    simp
  refine ⟨diophantine_congr (D.all hR hL) fun a x => ?_, diophantine_congr (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end FunctionClosureStep

theorem definable_function_closure_package : FunctionClosureStep := fun correctness uniformThetaSelfBound D =>
  { comp := fun hφ hf hWitness => FunctionClosureStep.interp_tree_reindex D hφ hf hWitness
    var := fun hf => FunctionClosureStep.definable_var D uniformThetaSelfBound hf
    int := fun hf => FunctionClosureStep.definable_int_cast D uniformThetaSelfBound hf
    val := fun hc hφ => FunctionClosureStep.definable_poly_eval D uniformThetaSelfBound hc hφ
    add := fun hφ hψ => FunctionClosureStep.definable_add D correctness hφ hψ
    sub := fun hφ hψ => FunctionClosureStep.definable_sub D correctness hφ hψ
    mul := fun hφ hψ => FunctionClosureStep.definable_mul D correctness hφ hψ
    div := fun hφ hψ => FunctionClosureStep.definable_div D correctness hφ hψ
    pow := fun hφ hn => FunctionClosureStep.definable_pow D uniformThetaSelfBound hφ hn
    ite := fun hb hφ hψ => FunctionClosureStep.interp_tree_ite D hb hφ hψ
    cons := fun hφ hψ => FunctionClosureStep.definable_prepend D hφ hψ
    pick := fun hT hψ => FunctionClosureStep.definable_select_coords D uniformThetaSelfBound hT hψ
    sum := fun hφ hl => FunctionClosureStep.definable_list_sum D hφ hl
    prod := fun hφ hl => FunctionClosureStep.definable_list_prod D hφ hl
    det := fun hn hφ => FunctionClosureStep.interp_det D uniformThetaSelfBound hn hφ
    extend8 := fun he hφ => FunctionClosureStep.definable_fintype_sum_and_prod D he hφ
    eq := fun hφ hψ => FunctionClosureStep.bidefinable_eq D correctness hφ hψ
    not := fun hR => FunctionClosureStep.bidefinable_not hR
    and := fun hR hS => FunctionClosureStep.bidefinable_and D hR hS
    or := fun hR hS => FunctionClosureStep.bidefinable_or D hR hS
    preimage3 := fun hR hl => FunctionClosureStep.bidefinable_list_quantifiers D hR hl
    below := fun hR hn => FunctionClosureStep.bidefinable_bounded_quantifiers D hR hn
    finiteUnion := fun he hR => FunctionClosureStep.definable_fintype_quantifiers D he hR }

end ArithmeticCore.SearchHeights2
