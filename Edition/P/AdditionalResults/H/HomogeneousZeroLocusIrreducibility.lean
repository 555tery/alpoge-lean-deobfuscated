/- Reading edition
Defines nonzero common zeros subject to additional polynomial equations and expresses
irreducibility through vanishing of products of homogeneous polynomials.
-/

import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets

namespace AbelianSetting2

namespace HomogeneousGenericPoints

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def IsNonzeroCommonZero (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def IsConstrainedCommonZero (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  IsNonzeroCommonZero ρ y ∧ ∀ p ∈ S, aeval y p = 0

def IsIrreducibleZeroLocus (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → aeval y q = 0

end HomogeneousGenericPoints

end AbelianSetting2
