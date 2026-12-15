/- Reading edition
Defines an embedding of six variables into five pairs of Witt coordinates and formulates
compatibility, weighted polynomial identities and bounded relation space membership.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly

noncomputable section
namespace ArithmeticCore.D
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

def firstThreeIndices : Fin 3 → Fin 5 := ![0, 1, 2]

def boundedPolyCount_bound (l : Fin 5) (j : Fin 2) : CoordIndex depthTwo := ⟨(l, (j : ℕ)), j.isLt⟩

def embedWittCoordinates (K : Type) [CommRing K] : hInitialBound3 K →ₐ[K] CoordPolynomial K depthTwo := MvPolynomial.rename fun v => boundedPolyCount_bound (firstThreeIndices v.1) v.2

def firstThreeWittCoeffs {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (firstThreeIndices v.1)).coeff v.2

def wittRelationValues (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (CoordPolynomial K depthTwo) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo K) (rho2 G m0 q)

def ternaryWittCoeff (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    hInitialBound3 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars G)).coeff i

def wittCoordinateCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    HomogeneousMonicForm a N G →
    (embedCurveThreeVars G).IsWeightedHomogeneous (hMul7 a) (a * N) ∧
    MvPolynomial.map wittConstCoeff (embedCurveThreeVars G) = embedCurveThreeVars (G.map (MvPolynomial.map wittConstCoeff)) ∧
    (∀ i < 2, embedWittCoordinates K (ternaryWittCoeff p K G i) = (wittRelationValues p K G m0 0).coeff i) ∧
    (wittRelationValues p K G m0 1).coeff 0 = MvPolynomial.C (wittConstCoeff m0) -
      (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) + MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) ∧
    (∀ P : hInitialBound3 K, ev K depthTwo ζ (embedWittCoordinates K P) = MvPolynomial.eval (firstThreeWittCoeffs ζ) P) ∧
    (MvPolynomial.eval ζ (rho2 G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (firstThreeWittCoeffs ζ) (ternaryWittCoeff p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : hInitialBound3 K), P.IsWeightedHomogeneous (hWidth a p) e →
      embedWittCoordinates K P ∈ weightAtMost p depthTwo K (wt a) ((e : ℝ) / p) ∧ embedWittCoordinates K P ∈ weightAtMost p depthTwo K 1 ((e : ℝ) / p)) ∧
    wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) = embedWittCoordinates K (MvPolynomial.X (0, 0)) ^ p

def PolynomialIdentities : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (liftPoly6 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N liftPoly6 C0 → (embedCurveThreeVars liftPoly6).IsWeightedHomogeneous (hMul7 a) (a * N) →
    CurveDifferentialHypotheses p a N (dehomogenizePermuted (liftPoly6.map (MvPolynomial.map wittConstCoeff))) b (specializeCorrection C0)
      (dehomogenize2 (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) →
    (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff)))).IsHomogeneous
      (a * N * (N - 1)) →
    twistedDerivation p K (ternaryWittCoeff p K liftPoly6 1) = -(renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff))) ^ (p - 1) *
      twistedDerivation p K (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) ∧
    (twistedDerivation p K (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff))))).IsWeightedHomogeneous (hWidth a p) (a * (N - 1)) ∧
    (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff)))).IsWeightedHomogeneous (hWidth a p) (a * N) ∧
    (ternaryWittCoeff p K liftPoly6 1).IsWeightedHomogeneous (hWidth a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
      evalBivariate8 (dehomogenizePermuted (liftPoly6.map (MvPolynomial.map wittConstCoeff))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (dehomogenize2 (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (twistedDerivation p K (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) ≠ 0)

def weightedRelationConstruction : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (w0 hWLowerBound Q : hInitialBound3 K) (Δ : MvPolynomial (Fin 2) K), ProjectorPropertiesStatement → ProjectorHomogeneityStatement → HomogeneousIdealCoeffStatement → 1 ≤ a → 1 ≤ N →
    twistedDerivation p K w0 ≠ 0 → twistedDerivation p K hWLowerBound = -(w0 ^ (p - 1) * twistedDerivation p K w0) →
    (twistedDerivation p K w0).IsWeightedHomogeneous (hWidth a p) (a * (N - 1)) → w0.IsWeightedHomogeneous (hWidth a p) (a * N) →
    hWLowerBound.IsWeightedHomogeneous (hWidth a p) (p * (a * N)) → Q.IsWeightedHomogeneous (hWidth a p) (wittDen p a N) →
    Δ.IsHomogeneous δ →
    renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (wittDen p a N + k1_2 p N), w0, hWLowerBound} →
    ∃ P A inverseEquations hKPow : hInitialBound3 K, P.IsWeightedHomogeneous (hWidth a p) (p * degreeBound17 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w0 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (twistedDerivation p K w0) ^ (2 * p) * MvPolynomial.eval ξ Q ^ baseMultiplicity a N) ∧
      renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * baseMultiplicity a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (degreeBound17 a N + 1)) + inverseEquations * w0 ^ p + hKPow * hWLowerBound ∧
      A.IsWeightedHomogeneous (hWidth a p) (p * (baseMultiplicity a N * δ + degreeBound17 a N) - p * (degreeBound17 a N + 1)) ∧
      inverseEquations.IsWeightedHomogeneous (hWidth a p) (p * (baseMultiplicity a N * δ + degreeBound17 a N) - p * (a * N)) ∧
      hKPow.IsWeightedHomogeneous (hWidth a p) (p * (baseMultiplicity a N * δ + degreeBound17 a N) - p * (a * N))

def boundedRelationSpaceMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (CoordPolynomial K depthTwo)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A inverseEquations hKPow : CoordPolynomial K depthTwo)
    (δ T n c k : ℕ), HomogeneousDivisionStatement → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) + MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ weightAtMost p depthTwo K 1 n → A ∈ weightAtMost p depthTwo K 1 c → inverseEquations ∈ weightAtMost p depthTwo K 1 c → hKPow ∈ weightAtMost p depthTwo K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (boundedPolyCount_bound 0 0), MvPolynomial.X (boundedPolyCount_bound 2 0)] Δ ^ (p * T) * P =
      A * wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) ^ (n + 1) + inverseEquations * (r 0).coeff 0 ^ p + hKPow * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) ^ (n + 1)} ⊔ relationSpace p K 2 k r) * weightAtMost p depthTwo K 1 k

end ArithmeticCore.D
