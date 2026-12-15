/- Reading edition
Defines the assertion that a derived three-variable natural number function is computable
whenever its two unary inputs and ternary input are computable.
-/

import P.Arithmetic.P.PrimeSelectionAndGramBoundAssembly

namespace ArithmeticCore.D

def combinedParameterComputability : Prop :=
  ∀ (B importedBlockSize : ℕ → ℕ) (coeffBound6 : ℕ → ℕ → ℕ → ℕ), Computable B → Computable importedBlockSize →
    Computable (fun q : ℕ × ℕ × ℕ => coeffBound6 q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => HasBoundedAlgebraicRelation4 B importedBlockSize coeffBound6 q.1 q.2.1 q.2.2)

end ArithmeticCore.D
