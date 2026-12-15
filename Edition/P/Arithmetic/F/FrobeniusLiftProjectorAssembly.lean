/- Reading edition
Defines weighted lifts in two Witt coordinates, a twisted derivation and an iterated
projector, then derives the auxiliary mod p polynomial statement from fifteen component
propositions about lifts, projectors and homogeneous division.
-/

import P.Arithmetic.B.BoundedCurveCongruenceStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial

abbrev hInitialBound3 (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def twoCoordinateWittTriple (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (hInitialBound3 K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i = 1 then MvPolynomial.X (j, 1) else 0
def renameToZerothCoordinates (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] hInitialBound3 K := MvPolynomial.rename fun j => (j, 0)
def hMul7 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]
def hWidth (a p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * hMul7 a v.1
def embedCurveThreeVars {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 3) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom (MvPolynomial.X 1)

section
variable {K : Type} [Field K]
def dehomogenize2 (Δ : BinaryPolynomial K) : K[X] := MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])] Δ
def dehomogenizePermuted (G : (BinaryPolynomial K)[X]) : K[X][X] := G.map (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom
def specializeCorrection (C0 : MvPolynomial (Fin 3) K) : K[X][X] :=
  MvPolynomial.aeval ![(1 : K[X][X]), (Polynomial.X : K[X][X]), Polynomial.C (Polynomial.X : K[X])] C0
def homogenizeBivariate (a e : ℕ) (u : K[X][X]) : hInitialBound3 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : hInitialBound3 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (e - j - a * i) *
    MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ j * MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i
def HeightSizeComparisons (p : ℕ) : hInitialBound3 K := MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (2, 1) - MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (0, 1)
def liftRelationMiddle (p a : ℕ) : hInitialBound3 K :=
  MvPolynomial.X (0, 0) ^ p * MvPolynomial.X (1, 1) - (a : hInitialBound3 K) * MvPolynomial.X (1, 0) ^ p * MvPolynomial.X (0, 1)
def homogenizedWittRelation (p a N : ℕ) (q qs qDouble : K[X][X]) : hInitialBound3 K :=
  homogenizeBivariate a (wittDen p a N) q + homogenizeBivariate a (wittDen p a N - (a + 1) * p) qs * liftRelationMiddle p a + homogenizeBivariate a (wittDen p a N - 2 * p) qDouble * HeightSizeComparisons p
end

def blockProjectionMatrix {B : Type} [CommRing B] (delta5 : B → B) (g u : B) : ℕ → B
  | 0 => u
  | 1 => delta5 u
  | j + 2 => g * delta5 (blockProjectionMatrix delta5 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (delta5 g * blockProjectionMatrix delta5 g u (j + 1))
def proj (p : ℕ) {K B : Type} [Field K] [CommRing B] [Algebra K B] (delta5 : Derivation K B B) (g w0 u : B) : B :=
  g ^ (2 * p) * u + ∑ j ∈ Finset.Ico 1 p,
    (-w0) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * blockProjectionMatrix delta5 g u j
def twistedDerivation (p : ℕ) (K : Type) [CommRing K] : Derivation K (hInitialBound3 K) (hInitialBound3 K) :=
  (MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) : Derivation K (hInitialBound3 K) (hInitialBound3 K)) -
    (MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) : hInitialBound3 K) ^ (p - 1) •
      (MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) : Derivation K (hInitialBound3 K) (hInitialBound3 K))

def WittLiftExpansionStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a e : ℕ)
  (f : MvPolynomial (Fin 3) (WittVector p K)), f.IsWeightedHomogeneous (hMul7 a) e →
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (hMul7 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) f).coeff 0 = renameToZerothCoordinates K (MvPolynomial.map wittConstCoeff f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) f).coeff 1 =
      ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittConstCoeff f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f)

structure Lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (liftPoly6 : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (C0 : MvPolynomial (Fin 3) K) : Prop where
  form : HomogeneousMonicForm a N liftPoly6
  data : ∃ (α β : K) (lam : BinaryPolynomial K), NondegenerateCurveData a N (liftPoly6.map (MvPolynomial.map wittConstCoeff)) α β lam
  hDiscNe7 : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff)))) ≠ 0
  hom : C0.IsWeightedHomogeneous (hMul7 a) (p * (a * N))
  hWLowerBound : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars liftPoly6)).coeff 1 =
      ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (embedCurveThreeVars liftPoly6)) ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0
  hPderivC : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (embedCurveThreeVars liftPoly6)) ^ p *
      MvPolynomial.X j ^ (p - 1) - MvPolynomial.map wittConstCoeff (embedCurveThreeVars liftPoly6) ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff (embedCurveThreeVars liftPoly6))

def LiftCongruenceExistsStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (liftPoly6 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K), Lift p K a N liftPoly6 C0 →
  ∃ b : K[X][X], CurveDifferentialHypotheses p a N (dehomogenizePermuted (liftPoly6.map (MvPolynomial.map wittConstCoeff))) b (specializeCorrection C0)
    (dehomogenize2 (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff)))))

def CurveRepresentationEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (a N : ℕ)
  (liftPoly6 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X]),
  Lift p K a N liftPoly6 C0 → 12 * a * N ^ 2 < p →
  CurveDifferentialHypotheses p a N (dehomogenizePermuted (liftPoly6.map (MvPolynomial.map wittConstCoeff))) b (specializeCorrection C0)
    (dehomogenize2 (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) →
  ∀ q qs qDouble R R' : K[X][X],
    DegreeCompatible p (dehomogenizePermuted (liftPoly6.map (MvPolynomial.map wittConstCoeff))) b (specializeCorrection C0)
      (dehomogenize2 (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) q qs qDouble R R' →
    Condition p a N (k1_2 p N : ℤ) R R' → LaurentPoly a (wittDen p a N : ℕ) q → LaurentPoly a ((wittDen p a N : ℤ) - (a + 1) * p) qs →
    LaurentPoly a ((wittDen p a N : ℤ) - 2 * p) qDouble →
    (homogenizedWittRelation p a N q qs qDouble).IsWeightedHomogeneous (hWidth a p) (wittDen p a N) ∧
    renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2]
            (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff))))) ^ p * homogenizedWittRelation p a N q qs qDouble ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (wittDen p a N + k1_2 p N), renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff))),
        (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars liftPoly6)).coeff 1} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (renameToZerothCoordinates K (embedCurveThreeVars (liftPoly6.map (MvPolynomial.map wittConstCoeff)))) = 0 →
      MvPolynomial.eval ξ ((MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars liftPoly6)).coeff 1) = 0 →
      ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] (normInAdjoinRoot (liftPoly6.map (MvPolynomial.map wittConstCoeff)) (derivative (liftPoly6.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 →
      evalBivariate8 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalBivariate8 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * (MvPolynomial.eval ξ (HeightSizeComparisons p) / ξ (0, 0) ^ (2 * p)) ≠ 0 →
      MvPolynomial.eval ξ (homogenizedWittRelation p a N q qs qDouble) ≠ 0

def ProjectorPropertiesStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (B : Type) [CommRing B] [IsDomain B]
  [Algebra K B] (delta5 : Derivation K B B) (g w0 hWLowerBound : B), g ≠ 0 → delta5 w0 = g → delta5 hWLowerBound = -(w0 ^ (p - 1) * g) →
  (∀ c u : B, delta5 c = 0 → proj p delta5 g w0 (c * u) = c * proj p delta5 g w0 u) ∧
  (∀ u v : B, proj p delta5 g w0 (u + v) = proj p delta5 g w0 u + proj p delta5 g w0 v) ∧
  (∀ u : B, proj p delta5 g w0 u - g ^ (2 * p) * u ∈ Ideal.span {w0}) ∧
  (∀ E : B, proj p delta5 g w0 (w0 * E) ∈ Ideal.span {w0 ^ p, hWLowerBound} ∧ proj p delta5 g w0 (hWLowerBound * E) ∈ Ideal.span {w0 ^ p, hWLowerBound})

def ProjectorHomogeneityStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a : ℕ) (eg e : ℤ) (g w0 u : hInitialBound3 K),
  g.IsWeightedHomogeneous (fun v => (hWidth a p v : ℤ)) eg → w0.IsWeightedHomogeneous (fun v => (hWidth a p v : ℤ)) (eg + a) →
  u.IsWeightedHomogeneous (fun v => (hWidth a p v : ℤ)) e →
  (proj p (twistedDerivation p K) g w0 u).IsWeightedHomogeneous (fun v => (hWidth a p v : ℤ)) (e + 2 * p * eg)

def HomogeneousIdealCoeffStatement : Prop := ∀ (K : Type) [Field K] {σ ι : Type} [Fintype ι] (w : σ → ℕ) (g : ι → MvPolynomial σ K) (eg : ι → ℕ)
  (P : MvPolynomial σ K) (e : ℕ), (∀ i, (g i).IsWeightedHomogeneous w (eg i)) → P.IsWeightedHomogeneous w e →
  P ∈ Ideal.span (Set.range g) →
  ∃ c : ι → MvPolynomial σ K, P = ∑ i, c i * g i ∧ ∀ i, (c i).IsWeightedHomogeneous w (e - eg i) ∧ (e < eg i → c i = 0)

def HomogeneousDivisionStatement : Prop := ∀ (K : Type) [Field K] (Δ : MvPolynomial (Fin 2) K) (δ T n L : ℕ), Δ.IsHomogeneous δ →
  MvPolynomial.eval ![0, 1] Δ ≠ 0 → T * δ + n ≤ L → ∀ F : MvPolynomial (Fin 2) K, F.IsHomogeneous L →
  ∃ A B : MvPolynomial (Fin 2) K, F = A * Δ ^ T + B * MvPolynomial.X 0 ^ (n + 1) ∧
    A.IsHomogeneous (L - T * δ) ∧ B.IsHomogeneous (L - (n + 1))

def AuxiliaryAssemblyStatement : Prop := WeightedMulStatement → charpolyCoeffDegreeBound → CurveDifferentialRankLowerBound → existsBoundedNondivisiblePair → pairedCongruenceClosure → differentialNondivisibility → existsPointwiseNonvanishingPair → boundedCongruenceRepresentatives → WittLiftExpansionStatement → LiftCongruenceExistsStatement → CurveRepresentationEstimate → ProjectorPropertiesStatement → ProjectorHomogeneityStatement → HomogeneousIdealCoeffStatement → HomogeneousDivisionStatement → AuxPolynomialModPStatement

theorem aux_poly_mod_p_of_components (h0 : WeightedMulStatement) (hZero10 : charpolyCoeffDegreeBound) (h1 : CurveDifferentialRankLowerBound) (h2 : existsBoundedNondivisiblePair) (h3 : pairedCongruenceClosure) (h4 : differentialNondivisibility) (h5 : existsPointwiseNonvanishingPair) (h6 : boundedCongruenceRepresentatives) (h7 : WittLiftExpansionStatement)
    (hInvDeriv : LiftCongruenceExistsStatement) (hNonvanish13 : CurveRepresentationEstimate) (hPowerLowerBound : ProjectorPropertiesStatement) (hTen3 : ProjectorHomogeneityStatement) (hTopLeftEqOne : HomogeneousIdealCoeffStatement) (hAlpha3 : HomogeneousDivisionStatement) (h12 : AuxiliaryAssemblyStatement) : AuxPolynomialModPStatement :=
  h12 h0 hZero10 h1 h2 h3 h4 h5 h6 h7 hInvDeriv hNonvanish13 hPowerLowerBound hTen3 hTopLeftEqOne hAlpha3

end ArithmeticCore.D
