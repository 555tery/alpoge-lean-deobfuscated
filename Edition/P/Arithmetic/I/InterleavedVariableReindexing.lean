/- Reading edition
Defines index maps that reshuffle even and odd interleaved variables, proves how
interleaved assignments transform under them and verifies they are computable, supporting
closure of existentially definable relations.
-/

import P.Arithmetic.S.SignedPolynomialReindexingAndVanishing

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable

namespace RelationClosureStep

def reindexEven (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def pairOddIndex (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def shiftedPairOddIndex (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def guardIndex (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def reassocIndex : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def guardedSystem (E : List SearchProcedure2) (e : ℕ) : List SearchProcedure2 := E.map fun c => pre (guardIndex e) (renameVars2 (shiftedPairOddIndex e) c)

def inverseSumPoly (l : List ℕ) : SearchProcedure2 := (l.map fun e => (false, [1, guardIndex e])) ++ [(true, [])]

theorem mixRows_one (x y : ℕ → ℂ) : interleave6 x y 1 = y 0 := mixRows_odd x y 0

theorem mixRows_comp_reindexEven (v : ℕ → ℕ) (x y : ℕ → ℂ) : interleave6 x y ∘ reindexEven v = interleave6 (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : reindexEven v (2 * k) = 2 * v k := by simp only [reindexEven, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_even]
  · have h : reindexEven v (2 * k + 1) = 2 * k + 1 := by simp only [reindexEven]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_odd]

theorem mixRows_comp_pairOddIndex (e : ℕ) (x y : ℕ → ℂ) : interleave6 x y ∘ pairOddIndex e = interleave6 x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : pairOddIndex e (2 * k) = 2 * k := by simp only [pairOddIndex]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_even]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : pairOddIndex e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [pairOddIndex, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_odd]

theorem mixRows_comp_shiftedPairOddIndex (e : ℕ) (x y : ℕ → ℂ) :
    interleave6 x y ∘ shiftedPairOddIndex e = interleave6 x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : shiftedPairOddIndex e (2 * k) = 2 * k := by simp only [shiftedPairOddIndex]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_even]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : shiftedPairOddIndex e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [shiftedPairOddIndex, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_odd]

theorem mixRows_guardIndex (e : ℕ) (x y : ℕ → ℂ) : interleave6 x y (guardIndex e) = y (1 + Nat.pair e 0) := mixRows_odd _ _ _

theorem mixRows_reassoc (x y w : ℕ → ℂ) : interleave6 x (interleave6 y w) ∘ reassocIndex = interleave6 (interleave6 x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : reassocIndex (2 * (2 * i)) = 2 * i := by simp only [reassocIndex]; split_ifs <;> omega
      simp only [Function.comp_apply, h, mixRows_even]
    · have h : reassocIndex (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [reassocIndex]; split_ifs <;> omega
      simp only [Function.comp_apply, h, mixRows_even, mixRows_odd]
  · have h : reassocIndex (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [reassocIndex]; split_ifs <;> omega
    simp only [Function.comp_apply, h, mixRows_odd]

theorem guardedSystem_saturated_iff (E : List SearchProcedure2) (e : ℕ) (z : ℕ → ℂ) :
    VanishesOn2 (guardedSystem E e) z ↔ ∀ c ∈ E, z (guardIndex e) * c.val (z ∘ shiftedPairOddIndex e) = 0 := by
  simp only [VanishesOn2, guardedSystem, List.forall_mem_map, val_pre, val_reindex]

theorem inverseSumPoly_val (l : List ℕ) (z : ℕ → ℂ) :
    (inverseSumPoly l).val z = z 1 * (l.map fun e => z (guardIndex e)).sum - 1 := by
  induction l with
  | nil => simp [inverseSumPoly, SearchProcedure2.val]
  | cons e l ih =>
    simp only [inverseSumPoly, SearchProcedure2.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem sum_ite_eq_filter_length {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem diophantine_congr {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : IsDiophantineRel R)
    (h : ∀ a x, R a x ↔ S a x) : IsDiophantineRel S := by
  obtain ⟨E, hE, hBounds⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (hBounds a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem computable_reindexEven {v : γ × ℕ → ℕ} (hWitness : Computable v) :
    Computable fun p : γ × ℕ => reindexEven (fun i => v (p.1, i)) p.2 := by
  simp only [reindexEven]
  exact Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_pairOddIndex {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => pairOddIndex (k p.1) p.2 := by
  simp only [pairOddIndex]
  exact Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_shiftedPairOddIndex {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => shiftedPairOddIndex (k p.1) p.2 := by
  simp only [shiftedPairOddIndex]
  exact Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_reassocIndex : Computable fun p : γ × ℕ => reassocIndex p.2 := by
  simp only [reassocIndex]
  exact Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop)
    (Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end RelationClosureStep

end ArithmeticCore.SearchHeights2
