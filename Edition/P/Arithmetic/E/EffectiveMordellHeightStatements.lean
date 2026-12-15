/- Reading edition
Defines explicit height bound statements for a base supplement, superelliptic equations,
smooth projective plane curves, and affine plane curves satisfying a height condition.
-/

import P.Arithmetic.N.NumberFieldCurveHeightStatements
import P.Arithmetic.E.ExplicitPlaneCurveHeightStatement

noncomputable section
namespace ArithmeticCore.EffectiveMordell3
open NumberField Polynomial D

def WeightedHeightLinearDegreeExponents : Prop := ∀ a N d : ℕ, weightedCurveHeightBound a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def sourceSuperelliptic : Prop := ∀ N m d : ℕ, SuperellipticDegreeCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      StatementData.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + univariateCoeffHeightSum f + Real.log |(discr F : ℝ)|)

def sourceSmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, ProjectiveSmoothnessCondition N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      StatementData.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + multivariateCoeffHeightSum G + Real.log |(discr F : ℝ)|)

def GenusTwoOrMoreCoordinateBound : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel2.AlgNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel2.IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G) → (∀ m, StatementData.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      StatementData.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end ArithmeticCore.EffectiveMordell3
