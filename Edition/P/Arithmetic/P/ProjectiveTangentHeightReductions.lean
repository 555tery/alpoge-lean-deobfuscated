/- Reading edition
Formulates reductions from normalized affine tangent estimates to projective estimates and
from complementary height bounds and bounded height finiteness to projective point
finiteness.
-/

module
public import P.Arithmetic.P.ProjectiveTangentFinitenessCriterion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2

open NumberField Height Module MvPolynomial

def TangentMinorHeightLowerBound2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : LogTangentForms ρ, s.SeparatesTangentDirections g →
    ∀ n : ℕ, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F),
      (∀ j, IsTangentVectorAt3 ρ z (y j)) → eval z g ≠ 0 → augmentedMinor z y ≠ 0 →
        (n + 1 + c) * logHeight z ≤ logHeight (augmentedMinor z y) + C

def InfiniteSubsetTangentHeightUpperBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))), S.Infinite →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set (Projectivization F (Fin (r + 1) → F))), S' ⊆ S ∧
      S'.Infinite ∧ ∀ P ∈ S', ∃ y : Fin n → Fin (r + 1) → F, augmentedMinor P.rep y ≠ 0 ∧
        logHeight (augmentedMinor P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
        ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
          ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0

def AffineTangentHeightUpperBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (b : Fin k) (T : Set (Fin k → F)), T.Infinite →
    (∀ z ∈ T, z b = 1 ∧ ∀ i, z i ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (T' : Set (Fin k → F)), T' ⊆ T ∧ T'.Infinite ∧
      ∀ z ∈ T', ∃ y : Fin n → Fin k → F, augmentedMinor z y ≠ 0 ∧
        logHeight (augmentedMinor z y) ≤ (n + 1 + ε) * logHeight z + C ∧
        ∀ G : MvPolynomial (Fin k) F, (∀ w ∈ T, eval w G = 0) → ∀ j, ∑ l, y j l * eval z (pderiv l G) = 0

def BoundedProjectiveHeightFiniteness : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ),
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B}.Finite

def ProjectivePointFinitenessReduction : Prop := TangentMinorHeightLowerBound2 → InfiniteSubsetTangentHeightUpperBound →
    BoundedProjectiveHeightFiniteness → ProjectivePointFiniteness

def AffineToProjectiveTangentBound : Prop := AffineTangentHeightUpperBound → InfiniteSubsetTangentHeightUpperBound

end ArithmeticCore.AmpleCotangent2
