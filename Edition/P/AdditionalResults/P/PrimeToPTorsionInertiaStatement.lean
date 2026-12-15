/- Reading edition
Defines residue congruences and states that inertia fixes all prime-to-p torsion points of
an abelian variety over a number field for sufficiently large primes.
-/

import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints

namespace AbelianVarietyArithmetic

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def actsByResiduePower (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def AbelianVariety3.InertiaFixesTorsion (A : AbelianVariety3 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ Invariant2 (Set.range i), actsByResiduePower e 1 ψ → ∀ P : A.PointsOverEmbedding i, P ^ N = 1 → HasLabelSymmetry ψ P P

end

def EventualPrimeToPTorsionInvariance : Prop :=
  ∀ (M : ComplexSubfield) [NumberField M] (A : AbelianVariety3 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : AlgNumbers →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.InertiaFixesTorsion (algebraMap M AlgNumbers) e N

end AbelianVarietyArithmetic
