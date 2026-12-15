/- Reading edition
Defines a homogenized polynomial multiplied by both coordinate variables and formulates
the approximation, squarefreeness, coefficient norm and p-adic estimates needed for
reduction.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions
public import P.Roth.H.HomogenizedRootApproximation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def augmentedHomogenization (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := homogenize5 d f * X 0 * X 1

def RidoutExponentBound : Prop := ∀ D t : ℕ, ExtendedAdmissibleKappa (chernoffDimensionParameter D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def AugmentedHomogenizationProperties : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    SquarefreeHomogeneousForm (d + 2) (augmentedHomogenization d f) ∧ binaryCoeffNorm (augmentedHomogenization d f) = integerPolynomialCoeffL1 f

def PadicProductLogBounds : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    logPartOutside S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end ArithmeticCore.Roth2
