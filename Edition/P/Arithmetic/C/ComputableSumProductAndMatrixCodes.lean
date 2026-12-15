/- Reading edition
Constructs computable codes for sum and product equations using odd variable indices,
bounds referenced indices and verifies evaluation identities including matrix
determinants.
-/

import P.Arithmetic.C.ComputablePolynomialGraphOperations

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable RelationClosureStep

namespace FunctionClosureStep

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : SearchProcedure2) : ℕ := (c.map fun m => m.2.sum).sum + 1

def sumEquationCode (L : List ℕ) : SearchProcedure2 := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def productConstraint2 (L : List ℕ) : SearchProcedure2 := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def pairsBelow (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem index_lt_bound (c : SearchProcedure2) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem val_congr4 (c : SearchProcedure2) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold SearchProcedure2.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem aeval_code_val {S : Type} [CommRing S] (g : ℕ → S) (c : SearchProcedure2) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := ringHom_map_val2 (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem aeval_odd_substitution (c : SearchProcedure2) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := ringHom_map_val2 (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := ringHom_map_val2 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem val_sum_equation_code (L : List ℕ) (z : ℕ → ℂ) :
    (sumEquationCode L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [sumEquationCode, SearchProcedure2.val]
  | cons e L ih =>
    simp only [sumEquationCode, SearchProcedure2.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem val_product_equation_code (L : List ℕ) (z : ℕ → ℂ) :
    (productConstraint2 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [productConstraint2, SearchProcedure2.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem mem_pairsBelow {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ pairsBelow m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem getD_map_zero (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem computable_bound2 {c : α → SearchProcedure2} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map hc (h := fun _ m => m.2.sum)
    (Computable2.tailComplementSum.list_nat_sum (Computable.snd.comp Computable.snd))))

theorem computable_sum_equation_code {l : α → List β} (hl : Computable l) :
    Computable fun a => sumEquationCode ((l a).map encode) := by
  unfold sumEquationCode
  exact Computable2.tailComplementSum.prepend (Computable2.tailComplementSum.map (Computable2.tailComplementSum.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (Computable2.tailComplementSum.prepend (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem computable_product_equation_code {l : α → List β} (hl : Computable l) :
    Computable fun a => productConstraint2 ((l a).map encode) := by
  unfold productConstraint2
  exact Computable2.tailComplementSum.prepend (Computable2.tailComplementSum.prepend (Computable.const []) ((Computable.const true).pair
    (Computable2.tailComplementSum.map (Computable2.tailComplementSum.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem computable_square_index_pairs {n : α → ℕ} (hn : Computable n) : Computable fun a => pairsBelow (n a) := by
  unfold pairsBelow
  exact Computable2.tailComplementSum.list_flat_map (Computable2.tailComplementSum.computable_list_range4 hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end FunctionClosureStep

end ArithmeticCore.SearchHeights2
