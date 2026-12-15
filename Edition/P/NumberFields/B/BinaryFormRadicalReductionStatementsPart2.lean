/- Reading edition
Defines the graph, height, Frobenius, Bézout, and factorization hypotheses used to reduce
binary form radical bounds to auxiliary polynomial and nonvanishing estimates.
-/

import P.NumberFields.S.SplitBinaryGraphWitnessConditionsPart2
import P.Arithmetic.B.BinaryFormHeightAndShearStatements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.Gadget

def GraphWittFamilyMap : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (auxiliaryPolynomialSystem r K G s₀ n₀ M i) = auxiliaryPolynomialSystem r K (map f G) (f s₀) (f n₀) (f M) i

def GraphWittFamilyBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, logHouse (G.coeff c) ≤ o) → r * logHouse s₀ ≤ o → logHouse n₀ ≤ o → logHouse M ≤ o →
    ∀ i, (auxiliaryPolynomialSystem r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, logHouse ((auxiliaryPolynomialSystem r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def LogHouseProductAndNormBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), logHouse (x * y) ≤ logHouse x + logHouse y ∧ logNorm2 x ≤ logHouse x

def FrobeniusPowerNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → ResidueClosureWittVectors p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) z (wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (X a ^ E)) ≠ 0

def BoundedShearBezout : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (shearPolynomial j G) ≠ 0 → 0 ≤ B →
    (∀ i, logHouse ((shearPolynomial j G).coeff i) ≤ B) →
    ∃ (resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), resultant4 ≠ 0 ∧
      u * dehomogenizeAtFirstOne (shearPolynomial j G) + w * Polynomial.derivative (dehomogenizeAtFirstOne (shearPolynomial j G)) = Polynomial.C resultant4 ∧
      logHouse resultant4 ≤ 8 * q ^ 2 * (B + 1)

def WittFactorizationOfBezout : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* ResidueClosureWittVectors p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C resultant4 → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ resultant4) → ∃ θ : Fin q → ResidueClosureWittVectors p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = splitBinaryForm (σ (eval ![0, 1] G)) θ

def radicalInstanceSize (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  requiredInstanceSize s (estimates_of_tangent_lift (auxiliaryLength s q n)) (kf (auxiliaryLength s q n)) 1 q n

def radicalBoundParameter (B : ℕ → ℕ) (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + exponentR2 q n) ^ 5 * (3 * initialNumeratorDegree q s (auxiliaryLength s q n) (estimates_of_tangent_lift (auxiliaryLength s q n)) + 9 + B (radicalInstanceSize s estimates_of_tangent_lift kf q n)) +
    B (radicalInstanceSize s estimates_of_tangent_lift kf q n)

def BinaryFormRadicalReduction : Prop :=
  WitnessSystemExistence → FrobeniusPowerInWittNullSpace → heightRecursionProperties → ∀ (B : ℕ → ℕ) (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    auxiliaryPolynomialFamilyExists q s estimates_of_tangent_lift kf → nonzeroVanishingBound B → binaryFormRadicalBound q (1 / (n + 1)) (radicalBoundParameter B s estimates_of_tangent_lift kf q n)

def RadicalReductionOfComponents : Prop :=
  GraphWittFamilyMap → GraphWittFamilyBounds → LogHouseProductAndNormBounds → FrobeniusPowerNonvanishing → BoundedShearBezout → WittFactorizationOfBezout → BinaryFormRadicalReduction

end ArithmeticCore.NumberFields.CoordDual
