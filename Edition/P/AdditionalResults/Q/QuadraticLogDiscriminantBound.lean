/- Reading edition
Formulates an upper bound for the logarithmic root discriminant involving the field
degree, modular height, matrix determinant class, and a quadratic logarithmic correction.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework

@[expose] public section

open ArithmeticResults StatementData Matrix Real Module

namespace LargeGaloisImages

def QuadraticLogRootDiscriminantBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    (ι : K →+* ℂ) (P : SixthRootPoint) (φ : ModMatrix p)
  (j : K), 37 ≤ p → ι j = modularJ P.τ → TracelessCMWitness ι P.τ φ → IsogenyDegreeCompatible p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ GaloisNormalizes σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  rootDiscriminant K ≤ 10 ^ 50 * (finrank ℚ K / primeWeight2 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + badReductionHeight p j) + 10 * log p ^ 2 * (1 + badReductionHeight p j)

end LargeGaloisImages
