/- Reading edition
Defines computability and correctness conditions for finite enumerations that assign each
eligible abelian variety a unique encoding invariant under group isomorphism.
-/

import P.AdditionalResults.A.AbelianVarietyEnumerationSpecifications

namespace AbelianVarietyEnumeration

open NumberField Module

abbrev EnumerationProcedure := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (EquationEncoding (Fin n → ℚ))

def IsComputableEnumeration (Φ : EnumerationProcedure) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (EquationEncoding (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def IsUniqueEncodingEnumeration (Φ : EnumerationProcedure) : Prop := ∀ (K : Ground2) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, IsIntegralMultiplicationTable β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : AbelianVariety2 K, QuotientRepresentation (β.equivFun.symm ·) x A) ∧
    ∀ A : AbelianVariety2 K, QuotientRepresentation (β.equivFun.symm ·) x A → A.GoodReductionAwayFrom b δ ∧
      ∀ B : AbelianVariety2 K, CategoryTheory.Iso B.toGrp A.toGrp → QuotientRepresentation (β.equivFun.symm ·) x B) ∧
    ∀ A : AbelianVariety2 K, A.GoodReductionAwayFrom b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ QuotientRepresentation (β.equivFun.symm ·) x A

end AbelianVarietyEnumeration
