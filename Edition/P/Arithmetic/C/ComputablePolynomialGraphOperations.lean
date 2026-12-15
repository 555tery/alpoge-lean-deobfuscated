/- Reading edition
Proves closure of computably represented function graphs under reindexing, branching and
auxiliary variables, and establishes representations for polynomial vanishing and
nonvanishing predicates.
-/

import P.Arithmetic.I.InterleavedVariableReindexing

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 Encodable RelationClosureStep

namespace FunctionClosureStep

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem mixRows_zero (x y : ℕ → ℂ) : interleave6 x y 0 = x 0 := mixRows_even x y 0

theorem mixRows_three (x y : ℕ → ℂ) : interleave6 x y 3 = y 1 := mixRows_odd x y 1

theorem encode_true2 : encode true = 1 := rfl

theorem encode_false2 : encode false = 0 := rfl

theorem encode_nat2 (n : ℕ) : encode n = n := rfl

theorem interp_congr2 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (h : ∀ a x, φ a x = ψ a x) : HasDefinableGraph ψ :=
  diophantine_congr hφ fun a x => by rw [h]

theorem exists_bool_values_iff {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem exists_unit_value_iff {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : DiophantineRelationClosure)
include D

theorem interp_tree_reindex {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : HasDefinableGraph φ) (hf : Computable f)
    (hWitness : Computable v) : HasDefinableGraph fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact diophantine_congr (D.comp hφ hf hv') fun a x => by simp

theorem interp_tree_shift {φ : β → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) : HasDefinableGraph fun b x => φ b fun i => x (i + 1) :=
  interp_tree_reindex D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem interp_tree_prod_unit {φ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) : HasDefinableGraph fun (p : α × Unit) x => φ p.1 x :=
  interp_tree_reindex D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem interp_tree_ite {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) : HasDefinableGraph fun a x => if b a then φ a x else ψ a x := by
  refine diophantine_congr (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem interp_tree_bool_choice {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hψ : HasDefinableGraph ψ) :
    HasDefinableGraph fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine interp_congr2 (interp_tree_ite D (b := fun p : α × Bool => p.2 = true)
    (Computable2.tailComplementSum.pred_eq Computable.snd (Computable.const true))
    (interp_tree_reindex D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (interp_tree_reindex D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem definable_exists_values {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : HasDefinableGraph φ)
    (hl : Computable l) (hQ : IsDiophantineRel Q) :
    IsDiophantineRel fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (interleave6 x y) := by
  have hWitness : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    Computable2.tailComplementSum.ite_guard (Computable2.tailComplementSum.pred_eq Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : IsDiophantineRel fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    diophantine_congr (D.comp (f := id) hφ Computable.id hWitness) fun p z => by simp
  have h2 : IsDiophantineRel fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (interleave6 x y))
    (diophantine_congr h2 fun a z => ?_)
  rw [mixRows_even_odd]

theorem interp_tree_of_auxiliary_values {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : HasDefinableGraph φ) (hl : Computable l) (hQ : IsDiophantineRel Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (interleave6 x y)) : HasDefinableGraph ψ :=
  diophantine_congr (definable_exists_values D (interp_tree_shift D hφ) hl hQ) fun a x => (h a x).symm

theorem representable_code_eq_zero {P : α → SearchProcedure2} (hP : Computable P) : IsDiophantineRel fun a z => (P a).val z = 0 :=
  diophantine_congr (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [aeval_val_X]

theorem representable_aeval_eq_zero (correctness : SignedPolynomialCorrectness) (P : MvPolynomial ℕ ℤ) : IsDiophantineRel fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (correctness [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem representable_aeval_ne_zero (correctness : SignedPolynomialCorrectness) (P : MvPolynomial ℕ ℤ) :
    IsDiophantineRel fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (correctness [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end FunctionClosureStep

end ArithmeticCore.SearchHeights2
