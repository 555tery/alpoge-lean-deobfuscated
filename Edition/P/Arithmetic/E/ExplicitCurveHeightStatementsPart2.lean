/- Reading edition
States height bounds for weighted equations, superelliptic curves and smooth plane curves.
The explicit constants use the bases 15aNd, 15(m+1)d and 15Nd, respectively.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2

noncomputable section
namespace ArithmeticCore.ControlledApproximation
open NumberField Polynomial D

def WeightedParameterHeightBound (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        StatementData.ht t ≤ A * (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β +
            multivariateCoeffHeightSum lam + Real.log |(discr F : ℝ)|) + B

def ExplicitCurveHeightBound : Prop := ∀ a N d : ℕ,
  WeightedParameterHeightBound a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def SuperellipticHeightBound : Prop := ∀ N m d : ℕ, SuperellipticDegreeCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      StatementData.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + univariateCoeffHeightSum f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def PlaneCurveHeightBound2 : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      StatementData.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + multivariateCoeffHeightSum G +
          Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end ArithmeticCore.ControlledApproximation
