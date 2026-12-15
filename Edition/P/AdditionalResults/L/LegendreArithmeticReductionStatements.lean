/- Reading edition
Formulates field descent, embedding compatibility, local smallness, and prime sum
estimates together with the implications needed to bound Legendre parameters and
j-heights.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.H.HeightAndAdicTransferProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coordinate_expression_eq_subgroup_value {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) : G.affineHeightCoordinates (legendreFiveTuple l C) = V.subgroupHeightCoordinates l C := by
  funext i
  fin_cases i <;> rfl

def TwoTorsionFieldDegreeBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (PrimeFieldClosure2 W) ≤ 6 * Module.finrank ℚ K

def SubgroupPolynomialSumDescent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ PrimeFieldClosure2 W) → (∑ᶠ S ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n), g.eval (pointX2 S)) ∈ PrimeFieldClosure2 W

def GaloisDiscriminantPrimeDichotomy : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (ratAdjoin lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.adicAbs2 v (ι lam) ≠ 1 ∨ Core.adicAbs2 v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          CongruentMod w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.adicAbs2 w a ≤ 1 → Core.adicAbs2 w (s a - a) < 1)

def SubgroupDataMapCompatibility : Prop :=
  ∀ (SampleDomain Target9 : Type) [Field SampleDomain] [Field Target9] [CharZero SampleDomain] [CharZero Target9] [DecidableEq SampleDomain]
    [DecidableEq Target9] (φ : SampleDomain →+* Target9) (l : SampleDomain)
    (m : (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt (φ l)).toAffine.Point),
    (∀ (x y : SampleDomain) (h : (legendreCurveAt l).toAffine.Nonsingular x y),
        ∃ h' : (legendreCurveAt (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      legendreSubgroupCard (φ l) (C.map m) = legendreSubgroupCard l C ∧ (∀ i, legendreFiveTuple (φ l) (C.map m) i = φ (legendreFiveTuple l C i)) ∧
        subgroupXProduct (φ l) (C.map m) = (subgroupXProduct l C).map φ ∧ V.indicatorWeight (φ l) (C.map m) = φ (V.indicatorWeight l C)

def ExtendedSubgroupMapCompatibility : Prop :=
  ∀ (SampleDomain Target9 : Type) [Field SampleDomain] [Field Target9] [CharZero SampleDomain] [CharZero Target9] [DecidableEq SampleDomain]
    [DecidableEq Target9] (φ : SampleDomain →+* Target9) (l : SampleDomain)
    (m : (legendreCurveAt l).toAffine.Point →+ (legendreCurveAt (φ l)).toAffine.Point),
    (∀ (x y : SampleDomain) (h : (legendreCurveAt l).toAffine.Nonsingular x y),
        ∃ h' : (legendreCurveAt (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (legendreCurveAt l).toAffine.Point) [Finite C],
      (legendreSubgroupCard (φ l) (C.map m) = legendreSubgroupCard l C ∧ (∀ i, legendreFiveTuple (φ l) (C.map m) i = φ (legendreFiveTuple l C i)) ∧
        subgroupXProduct (φ l) (C.map m) = (subgroupXProduct l C).map φ ∧ V.indicatorWeight (φ l) (C.map m) = φ (V.indicatorWeight l C)) ∧
      subgroupXSum (φ l) (C.map m) = φ (subgroupXSum l C) ∧ subgroupDerivativeSum (φ l) (C.map m) = φ (subgroupDerivativeSum l C) ∧
        subgroupCubicMoment (φ l) (C.map m) = φ (subgroupCubicMoment l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def AuxiliaryGaloisFieldProperties : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ fr : Frame W,
      NumberField (HasCompatibleGaloisLift fr T) ∧ IsGalois ℚ (HasCompatibleGaloisLift fr T) ∧ (∀ x ∈ PrimeFieldClosure2 W, x ∈ HasCompatibleGaloisLift fr T) ∧
      ∀ fr' ∈ ({fr, fr.swapFirstTwo, fr.swapLastTwo} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ HasCompatibleGaloisLift fr T) (torsionPoint3 : (legendreCurveAt (⟨fr'.lam, hl⟩ : HasCompatibleGaloisLift fr T)).toAffine.Point),
          addOrderOf torsionPoint3 = N ∧ ((pointX2 torsionPoint3 : HasCompatibleGaloisLift fr T) : AlgebraicClosure K) = pointX2 (fr'.point2 T) ∧
            ((hInvLogMulLe torsionPoint3 : HasCompatibleGaloisLift fr T) : AlgebraicClosure K) = hInvLogMulLe (fr'.point2 T)

def LocalSmallSubgroupValue : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.swapFirstTwo, fr.swapLastTwo} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (PrimeFieldClosure2 W)), Core.adicAbs2 v (2 * (N : PrimeFieldClosure2 W)) = 1 →
        Core.adicAbs2 v fr'.lambdaInSplittingField < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) ≠ 0 ∧ ∃ hγ : V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α) ∈ PrimeFieldClosure2 W,
          Core.adicAbs2 v (⟨V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α), hγ⟩ : PrimeFieldClosure2 W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeight2 (V.indicatorWeight fr'.lam (fr'.natSmulCancels N T α)) ≤ 2 * affineHeight2 fr'.lam + 20 * Real.log (2 * N)

def RadicalBoundFromLocalEstimates : Prop :=
  LocalSmallSubgroupValue → G.FinitePlaceLogSumBound → G.DivisorCountBound4 → G.NormalizedLogRadicalFormula → G.PrimeIdealLogNormSumBound → G.AdicFinitePlaceInjection → G.AdicAbsoluteValueProperties → G.AffineHeightOneSubAndInv → LambdaRadicalBound

def LargeDiscriminantPrimeSumBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
    AdmissibleSetup W N T → 5 ≤ N → ∀ (fr : Frame W) (extDegree : ℕ), 1024 ≤ extDegree →
      affineHeight2 fr.lam ≤ (Core.towerBound4 extDegree : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.towerBound4 extDegree : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.towerBound4 extDegree < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (ratAdjoin fr.lambdaInSplittingField) ∧
            ∀ v : HeightOneSpectrum (𝓞 (PrimeFieldClosure2 W)), (p : 𝓞 (PrimeFieldClosure2 W)) ∈ v.asIdeal →
              v.valuation (PrimeFieldClosure2 W) fr.lambdaInSplittingField = 1 ∧ v.valuation (PrimeFieldClosure2 W) (1 - fr.lambdaInSplittingField) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / extDegree + (Core.towerBound4 extDegree : ℝ))

def DiscriminantFromPrimeSum : Prop := LargeDiscriminantPrimeSumBound → BinaryField → AuxiliaryGaloisFieldProperties → G.NormalizedLogRadicalFormula → G.AdicAbsoluteValueProperties → LambdaDiscriminantTrichotomy

def LargeOrderLambdaHeightBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
      AdmissibleSetup W N T → stripRegion A B (Module.finrank ℚ K) ^ k1_2 < N → ∀ fr : Frame W,
        fr.H ≤ (stripRegion A B (Module.finrank ℚ K) : ℝ) * (Core.towerBound4 (stripRegion A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def LambdaHeightFromArithmeticBounds : Prop := TwoTorsionFieldDegreeBound → G.WeightedRadicalMonotonicity → G.NormalizedLogRadicalFormula → LambdaRadicalBound → LambdaDiscriminantTrichotomy → LargeOrderLambdaHeightBound

def OrderOrJHeightFromLambdaHeight : Prop := G.LegendreJHeightBound → LargeOrderLambdaHeightBound → OrderOrJHeightBound

end

end CyclicIsogenyBounds.F
