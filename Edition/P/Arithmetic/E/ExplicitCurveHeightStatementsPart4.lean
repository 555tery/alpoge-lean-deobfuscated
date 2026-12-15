/- Reading edition
States explicit height bounds for a base supplement, superelliptic curves, smooth plane
curves of degree at least four and irreducible affine models subject to a function-field
genus bound.
-/

import P.Arithmetic.E.ExplicitCurveHeightStatementsPart2
import P.Arithmetic.E.ExplicitPlaneCurveHeightStatementPart2

noncomputable section
namespace ArithmeticCore.EffectiveMordell2
open NumberField Polynomial D

def WeightedHeightLinearDegreeExponents : Prop := ∀ a N d : ℕ,
  ControlledApproximation.WeightedParameterHeightBound a N d ((15 * a * N * d : ℝ) ^ (16 * 10 ^ 7 * d)) ((15 * a * N * d : ℝ) ^ (31 * 10 ^ 14 * d))

def sourceSuperelliptic : Prop := ∀ N m d : ℕ, SuperellipticDegreeCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      StatementData.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + univariateCoeffHeightSum f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)

def sourceSmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      StatementData.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + multivariateCoeffHeightSum G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)

def GenusTwoOrMoreCoordinateBound : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      StatementData.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end ArithmeticCore.EffectiveMordell2
