/- Reading edition
Defines weighted homogenization and Witt coordinate equations and states how derivative
identities, homogeneous relations, and evaluation bounds yield a nonvanishing auxiliary
polynomial.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialHeightReduction
import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses
import P.Arithmetic.W.WittCoordinateRelationStatements

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open D (hInitialBound3 twoCoordinateWittTriple renameToZerothCoordinates twistedDerivation LaurentPoly DegreeCompatible evalBivariate8 depthTwo wittConstCoeff boundedPolyCount_bound embedWittCoordinates firstThreeWittCoeffs)

def homogenizationWeights (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def level2 (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : hInitialBound3 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : hInitialBound3 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def dehomogenizeAtOne (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : hInitialBound3 K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : hInitialBound3 K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def homogenizedWittRelation (p a N : ℕ) (q qs qDouble : K[X][X]) : hInitialBound3 K :=
  hom a N (2 * N * wittDen p a N) q + hom a N (2 * N * wittDen p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * wittDen p a N - p * (2 * N + 1)) qDouble * lead p (2 * N) 0
def wittFirstCoordinatePolynomial (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : hInitialBound3 K :=
  ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (weightedHomogenize a N G) ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0
structure WittCorrectionConditions (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (homogenizationWeights a N) (p * (2 * N * (a * N)))
  hPderivC : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (weightedHomogenize a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    weightedHomogenize a N G ^ (p - 1) * MvPolynomial.pderiv j (weightedHomogenize a N G)
end

def homogenizedWittCoeff (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : hInitialBound3 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (weightedHomogenize a N G)).coeff i
def wittRelationValues (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (CoordPolynomial K depthTwo) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo K) (rho2 a N G m0 q)

def MapsIntegerSteps : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  RectangleRepresentation a N G → ∃ C0, WittCorrectionConditions p a N (G.map (mapRingHom wittConstCoeff)) C0 ∧
    homogenizedWittCoeff p K a N G 0 = renameToZerothCoordinates K (weightedHomogenize a N (G.map (mapRingHom wittConstCoeff))) ∧ homogenizedWittCoeff p K a N G 1 = wittFirstCoordinatePolynomial p a N (G.map (mapRingHom wittConstCoeff)) C0

def auxiliaryDataFromWittCorrection : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), MonicRelationDegreeConditions a N l G → Irreducible G → WittCorrectionConditions p a N G C0 →
  ∃ b, CurveDifferentialHypotheses p a N G b (dehomogenizeAtOne C0) (norm2 G (derivative G))

def PolynomialIdentities : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), CurveDifferentialHypotheses p a N G b (dehomogenizeAtOne C0) Δ → WittCorrectionConditions p a N G C0 →
  twistedDerivation p K (wittFirstCoordinatePolynomial p a N G C0) = -(renameToZerothCoordinates K (weightedHomogenize a N G) ^ (p - 1) * twistedDerivation p K (renameToZerothCoordinates K (weightedHomogenize a N G))) ∧
  (twistedDerivation p K (renameToZerothCoordinates K (weightedHomogenize a N G))).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * (a * (N - 1))) ∧
  (renameToZerothCoordinates K (weightedHomogenize a N G)).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * (a * N)) ∧
  (wittFirstCoordinatePolynomial p a N G C0).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (renameToZerothCoordinates K (weightedHomogenize a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    evalBivariate8 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (twistedDerivation p K (renameToZerothCoordinates K (weightedHomogenize a N G))) ≠ 0

def homogenizedAuxiliaryNonvanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), CurveDifferentialHypotheses p a N G b (dehomogenizeAtOne C0) Δ → WittCorrectionConditions p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs qDouble ρ R R' : K[X][X], Condition p a N Δ (k1_2 p N : ℤ) R R' → LaurentPoly a (D.wittDen p a N : ℕ) q →
    LaurentPoly a ((D.wittDen p a N : ℤ) - (a + 1) * p) qs → LaurentPoly a ((D.wittDen p a N : ℤ) - 2 * p) qDouble →
    LaurentPoly a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + dehomogenizeAtOne C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * qDouble - (R' + D.coeffwiseDerivative2 G ^ p * ρ) →
    (homogenizedWittRelation p a N q qs qDouble).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * wittDen p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * homogenizedWittRelation p a N q qs qDouble ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * wittDen p a N + 2 * N * k1_2 p N), renameToZerothCoordinates K (weightedHomogenize a N G), wittFirstCoordinatePolynomial p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (renameToZerothCoordinates K (weightedHomogenize a N G)) = 0 → MvPolynomial.eval ξ (wittFirstCoordinatePolynomial p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      evalBivariate8 R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        evalBivariate8 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (homogenizedWittRelation p a N q qs qDouble) ≠ 0

def WeightedHomogeneousPowerDecomposition : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : hInitialBound3 K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (2 * N * (T * δ))

def weightedHomogeneousRelationStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (w0 hWLowerBound Q leftKer : hInitialBound3 K), ω 2 = 1 → twistedDerivation p K w0 ≠ 0 → twistedDerivation p K hWLowerBound = -(w0 ^ (p - 1) * twistedDerivation p K w0) →
  (twistedDerivation p K w0).IsWeightedHomogeneous (level2 ω p) eg → w0.IsWeightedHomogeneous (level2 ω p) (eg + ω 1) →
  hWLowerBound.IsWeightedHomogeneous (level2 ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (level2 ω p) D →
  leftKer.IsWeightedHomogeneous (level2 ω p) δ → leftKer ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), w0, hWLowerBound} →
  e ≤ T * (D + κ) →
  ∃ P A inverseEquations hKPow : hInitialBound3 K, P.IsWeightedHomogeneous (level2 ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w0 = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (twistedDerivation p K w0) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    leftKer ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + inverseEquations * w0 ^ p + hKPow * hWLowerBound ∧
    A.IsWeightedHomogeneous (level2 ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    inverseEquations.IsWeightedHomogeneous (level2 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    hKPow.IsWeightedHomogeneous (level2 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def WittRelationSpanMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (CoordPolynomial K depthTwo)) (m : K) (P A inverseEquations hKPow : CoordPolynomial K depthTwo) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) + MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) →
  P ∈ weightAtMost p depthTwo K 1 c → A ∈ weightAtMost p depthTwo K 1 c → inverseEquations ∈ weightAtMost p depthTwo K 1 c → hKPow ∈ weightAtMost p depthTwo K 1 c →
  MvPolynomial.X (boundedPolyCount_bound 2 0) ^ (p * e) * P =
    A * wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) ^ (n + 1) + inverseEquations * (r 0).coeff 0 ^ p + hKPow * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔ relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k

def WittRelationCoordinateBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, embedWittCoordinates K (homogenizedWittCoeff p K a N G i) = (wittRelationValues p K a N G m0 0).coeff i) ∧
  (wittRelationValues p K a N G m0 1).coeff 0 = MvPolynomial.C (wittConstCoeff m0) -
    (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) + MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) ∧
  (∀ P : hInitialBound3 K, ev K depthTwo ζ (embedWittCoordinates K P) = MvPolynomial.eval (firstThreeWittCoeffs ζ) P) ∧
  (MvPolynomial.eval ζ (rho2 a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (firstThreeWittCoeffs ζ) (homogenizedWittCoeff p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : hInitialBound3 K), P.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) e →
    embedWittCoordinates K P ∈ weightAtMost p depthTwo K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ embedWittCoordinates K P ∈ weightAtMost p depthTwo K 1 ((e : ℝ) / p)) ∧
  wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) = embedWittCoordinates K (MvPolynomial.X (0, 0)) ^ p

def wittAuxiliaryFromComponentBounds : Prop := existsPointwiseNonvanishingPair → boundedRepresentativesWithWitness → MapsIntegerSteps → auxiliaryDataFromWittCorrection → PolynomialIdentities → homogenizedAuxiliaryNonvanishing → WeightedHomogeneousPowerDecomposition → weightedHomogeneousRelationStatement → WittRelationSpanMembership →
  WittRelationCoordinateBounds → AuxPolynomialModPStatement

end ArithmeticCore.EffectiveDiophantineBounds
