/- Reading edition
Establishes closure of computably definable complex-valued functions under binary and
unary operations, field arithmetic, variable indexing, integer constants, powers,
polynomial evaluation, list and finite sums and products, prepending, and indexed
coordinate selection.
-/

import P.Arithmetic.C.ComputableSumProductAndMatrixCodes

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable RelationClosureStep

namespace FunctionClosureStep

variable {α β : Type} [Primcodable α] [Primcodable β] (D : DiophantineRelationClosure)
include D

theorem definable_binop {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : IsDiophantineRel fun (_ : α) z => Q z) (hQIff : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) : HasDefinableGraph fun a x => op (φ a x) (ψ a x) := by
  refine interp_tree_of_auxiliary_values D (interp_tree_bool_choice D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [hQIff, mixRows_zero, mixRows_three, mixRows_one]
  exact (exists_bool_values_iff (G := fun u v => x 0 = op u v)).symm

theorem definable_unop {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : IsDiophantineRel Q)
    (hQIff : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : HasDefinableGraph φ) : HasDefinableGraph fun a x => op a (φ a x) := by
  refine interp_tree_of_auxiliary_values D (interp_tree_prod_unit D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [hQIff, mixRows_zero, mixRows_one]
  exact (exists_unit_value_iff (G := fun u => x 0 = op a u)).symm

theorem definable_add (correctness : SignedPolynomialCorrectness) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun a x => φ a x + ψ a x :=
  definable_binop D (op := (· + ·)) (representable_aeval_eq_zero D correctness (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem definable_sub (correctness : SignedPolynomialCorrectness) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun a x => φ a x - ψ a x :=
  definable_binop D (op := (· - ·)) (representable_aeval_eq_zero D correctness (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem definable_mul (correctness : SignedPolynomialCorrectness) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun a x => φ a x * ψ a x :=
  definable_binop D (op := (· * ·)) (representable_aeval_eq_zero D correctness (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem definable_div (correctness : SignedPolynomialCorrectness) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun a x => φ a x / ψ a x := by
  have hQ : IsDiophantineRel fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    diophantine_congr (D.or (D.and (representable_aeval_eq_zero D correctness (X 1)) (representable_aeval_eq_zero D correctness (X 0)))
      (D.and (representable_aeval_ne_zero D correctness (X 1)) (representable_aeval_eq_zero D correctness (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine definable_binop D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem definable_var (closure7 : PolyFamilyClosure) {f : α → ℕ} (hf : Computable f) : HasDefinableGraph fun a x => x (f a) :=
  diophantine_congr (D.zero (closure7.sub (closure7.var (f := fun _ : α => 0) (Computable.const 0))
    (closure7.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem definable_int_cast (closure7 : PolyFamilyClosure) {f : α → ℤ} (hf : Computable f) : HasDefinableGraph fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  diophantine_congr (D.zero (closure7.sub (closure7.var (f := fun _ : α => 0) (Computable.const 0)) (closure7.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem definable_pow (closure7 : PolyFamilyClosure) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : HasDefinableGraph φ) (hn : Computable n) :
    HasDefinableGraph fun a x => φ a x ^ n a := by
  have hP : IsComputablePolyFamily fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    closure7.sub (closure7.var (f := fun _ : α => 0) (Computable.const 0))
      (closure7.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (closure7.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact definable_unop D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem definable_poly_eval (closure7 : PolyFamilyClosure) {c : α → SearchProcedure2} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : HasDefinableGraph φ) :
    HasDefinableGraph fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : IsComputablePolyFamily fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : IsComputablePolyFamily fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := closure7.var (by fun_prop)
  have hP := closure7.sub (closure7.var (f := fun _ : α => 0) (Computable.const 0)) (closure7.subst h0 h1)
  refine interp_tree_of_auxiliary_values D hφ (l := fun a => List.range (bound (c a))) (Computable2.tailComplementSum.computable_list_range4 (computable_bound2 hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, aeval_odd_substitution, mixRows_zero, mixRows_odd, encode_nat2, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact val_congr4 _ fun m hm i hi => hy i (index_lt_bound _ m hm i hi)

theorem definable_list_sum {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : HasDefinableGraph φ) (hl : Computable l) :
    HasDefinableGraph fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine interp_tree_of_auxiliary_values D hφ hl (representable_code_eq_zero D (P := fun a => sumEquationCode ((l a).map encode)) (computable_sum_equation_code hl))
    fun a x => ?_
  simp only [val_sum_equation_code, List.map_map, Function.comp_def, mixRows_zero, mixRows_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem definable_list_prod {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : HasDefinableGraph φ) (hl : Computable l) :
    HasDefinableGraph fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine interp_tree_of_auxiliary_values D hφ hl (representable_code_eq_zero D (P := fun a => productConstraint2 ((l a).map encode)) (computable_product_equation_code hl))
    fun a x => ?_
  simp only [val_product_equation_code, List.map_map, Function.comp_def, mixRows_zero, mixRows_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem interp_det (closure7 : PolyFamilyClosure) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : HasDefinableGraph φ) :
    HasDefinableGraph fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : IsComputablePolyFamily fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    closure7.sub (closure7.var (f := fun _ : α => 0) (Computable.const 0))
      (closure7.det hn (closure7.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine interp_tree_of_auxiliary_values D hφ (l := fun a => pairsBelow (n a)) (computable_square_index_pairs hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, mixRows_zero, mixRows_odd, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (mem_pairsBelow i.2 j.2)

theorem definable_fintype_sum_and_prod {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : IsComputableEnumeration2 e) (hφ : HasDefinableGraph φ) :
    (HasDefinableGraph fun a x => ∑ i, φ (a, e a i) x) ∧ HasDefinableGraph fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, hMain3⟩ := he
  refine ⟨interp_congr2 (definable_list_sum D hφ hL) fun a x => ?_, interp_congr2 (definable_list_prod D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, hMain3, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, hMain3, Multiset.map_map]
    rfl

theorem definable_prepend {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun (p : α × ℕ) x => prepend (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine interp_congr2 (interp_tree_ite D (b := fun p : α × ℕ => p.2 = 0) (Computable2.tailComplementSum.pred_eq Computable.snd (Computable.const 0))
    (interp_tree_reindex D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (interp_tree_reindex D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem definable_select_coords (closure7 : PolyFamilyClosure) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun (p : α × ℕ) x => selectCoordinates (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (Computable2.tailComplementSum.list_get_default (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine interp_congr2 (interp_tree_ite D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (Computable2.tailComplementSum.pred_nat_lt Computable.snd (Computable2.tailComplementSum.list_length2 (hT.comp Computable.fst)))
    (interp_tree_reindex D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (definable_int_cast D closure7 (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [SearchHeights2.selectCoordinates, getD_map_zero]
  split_ifs <;> simp

end FunctionClosureStep

end ArithmeticCore.SearchHeights2
