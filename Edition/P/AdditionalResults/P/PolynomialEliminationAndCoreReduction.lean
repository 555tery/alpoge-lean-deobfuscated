/- Reading edition
Defines polynomial constructions for Taylor remainders and variable elimination, then
combines presentation existence with specialization bounds to derive the core estimate.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions
import P.AdditionalResults.E.EliminationFrameworkDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

abbrev TenVarPoly : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : TenVarPoly →+* F := (aeval x).toRingHom

def firstCoordinateDifference : TenVarPoly := secondBlockVariable 0 - firstBlockVariable 0

def liftFirstCoordinates (b : Y) : TenVarPoly := bind₁ firstBlockVariable b

def combinedTaylorRemainder (μ c : ℕ) : TenVarPoly :=
  C (μ.factorial : ℤ) * firstCoordinateDifference ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i)

def scaledTaylorTail (μ T c : ℕ) : Polynomial TenVarPoly :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        liftFirstCoordinates ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i)))) * Polynomial.X ^ (j - μ - 1)

def homogenizedEval5 {F : Type*} [CommRing F] (weightAt : Polynomial TenVarPoly) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (weightAt.natDegree + 1), ev x (weightAt.coeff n) * u ^ n * v ^ (weightAt.natDegree - n)

def HasEliminatingCombination (z : ℕ) (f g : TenVarPoly) : Prop :=
  ∃ A B : TenVarPoly, A.vars ⊆ lowerIndexFinset z ∧ B.vars ⊆ lowerIndexFinset z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ lowerIndexFinset (z - 1)

def combinedEliminationPolynomial (lam : Fin 10 → TenVarPoly) (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly) :
    Polynomial TenVarPoly :=
  Polynomial.C (C (((T' + μ).factorial ^ weightAt.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (weightAt.natDegree + 1),
      Polynomial.C (weightAt.coeff (weightAt.natDegree - i) *
          C (((T' + μ).factorial ^ (weightAt.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) ^ i

def inverseShearPoint {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (shearInverse2 j c i)

def shearPolynomialFamily (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → TenVarPoly) : Fin 10 → TenVarPoly :=
  fun i => bind₁ (shearMap j c) (P i)

def composeInverseShear (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → TenVarPoly) : Fin 10 → TenVarPoly :=
  fun i => bind₁ mu (shearInverse2 j c i)

def PureShimura2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → TenVarPoly), 1024 ≤ δ → IsEliminationSetup x z δ ξ lam mu m →
    (∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ) →
    ∀ (hFirstCond hSum8 : Fin 10) (c1 c2 : Fin 10 → ℕ), hFirstCond.val < z → hSum8.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      IsEliminationSetup x z δ (inverseShearPoint hFirstCond c1 ξ) (shearPolynomialFamily hFirstCond c1 lam) (composeInverseShear hFirstCond c1 mu) (shearPolynomialFamily hFirstCond c1 m) ∧
      IsEliminationSetup x z δ (inverseShearPoint hSum8 c2 (inverseShearPoint hFirstCond c1 ξ)) (shearPolynomialFamily hSum8 c2 (shearPolynomialFamily hFirstCond c1 lam))
        (composeInverseShear hSum8 c2 (composeInverseShear hFirstCond c1 mu)) (shearPolynomialFamily hSum8 c2 (shearPolynomialFamily hFirstCond c1 m))

def BoundedDifferenceRelation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → TenVarPoly),
    1024 ≤ δ → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m →
    ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η →
      ∃ N : Polynomial TenVarPoly, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ eliminationOrder δ ∧
        (∀ i, (N.coeff i).vars ⊆ lowerIndexFinset z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          mvPolynomialCoeffNorm (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (firstCoordGap lam η) = 0

def ConstantTermAdicSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial TenVarPoly) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.adicAbs2 w t < 1 ∧
      Core.adicAbs2 w ((N.map (ev ξ)).eval t) ≤ Core.adicAbs2 w t) →
    ∑ w ∈ S, Real.log (Core.adicAbs2 w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def ShearWithNonzeroDerivative : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → TenVarPoly)
    (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField),
    (∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ hPos13 : TenVarPoly, hPos13.vars ⊆ lowerIndexFinset z → 0 < hPos13.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ hPos13.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        IsLeadingNonconstant w (bind₁ (shearMap w c) hPos13) ∧
        ∀ d' : Derivation ℚ ValuedField ValuedField, IsDualDerivationOn z (fun i => aeval η (shearInverse2 w c i)) d' w → d' l ≠ 0

def ValuationCountBound : Prop :=
  ∀ (ackermannBound2 K : Type) [Field ackermannBound2] [CharZero ackermannBound2] [Field K] [Algebra ackermannBound2 K] (σ : K),
    Transcendental ackermannBound2 σ → FiniteDimensional (IntermediateField.adjoin ackermannBound2 {σ}) K →
    ∀ (N : Polynomial ackermannBound2) (ρ diagScale : ℕ), N ≠ 0 → N.natDegree ≤ diagScale →
      Module.finrank (IntermediateField.adjoin ackermannBound2 {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, IsAdaptedValuation (κ := ackermannBound2) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ diagScale * ρ

def SimultaneousRemainderSelection : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x firstCoordinateDifference ≠ 0 →
      (∀ j, 0 < nu j (aeval x firstCoordinateDifference) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (taylorRemainderPoly μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (combinedTaylorRemainder μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (combinedTaylorRemainder μ c)) = min (nu j (aeval x firstCoordinateDifference ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (taylorRemainderPoly μ i))) ∧
          nu j (aeval x (combinedTaylorRemainder μ c)) ≤ nu j (aeval x firstCoordinateDifference ^ μ)

def boundConstant : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → TenVarPoly),
    1024 ≤ δ → ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ hPos13 : TenVarPoly, IsLeadingNonconstant w hPos13 → hPos13.totalDegree ≤ δ ^ 14 →
    firstCoordGap lam η ≠ 0 →
    (∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
      0 < nu (firstCoordGap lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (taylorRemainderPoly (finalDegreeBound δ) i)) / ((finalDegreeBound δ).factorial : ValuedField)) ≤
          (((finalDegreeBound δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
        0 < nu (aeval η hPos13) →
          nu (aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c))) = min (nu (firstCoordGap lam η ^ (finalDegreeBound δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (taylorRemainderPoly (finalDegreeBound δ) i)))) ∧
            nu (aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c))) ≤ nu (firstCoordGap lam η ^ finalDegreeBound δ)

def hTwoLeX2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → TenVarPoly), 1024 ≤ δ → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m →
    ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ hPos13 : TenVarPoly, IsLeadingNonconstant w hPos13 → hPos13.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → firstCoordGap lam η ≠ 0 → aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)) ≠ 0 →
    (∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
      0 < nu (aeval η hPos13) →
        nu (aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c))) ≤ nu (firstCoordGap lam η ^ finalDegreeBound δ)) →
    ∃ weightAt : Polynomial TenVarPoly,
      (∀ n, (weightAt.coeff n).vars ⊆ lowerIndexFinset z) ∧ (∀ n ≤ weightAt.natDegree, (weightAt.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      homogenizedEval5 weightAt η (firstCoordGap lam η ^ finalDegreeBound δ) (aeval η (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c))) = 0 ∧
      HasEliminatingCombination z hPos13 weightAt.leadingCoeff

def EliminationStatement2 : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ hPos13 exists_injective_family_of_distinct_fibers : TenVarPoly, IsLeadingNonconstant w hPos13 → hPos13.totalDegree ≤ δ ^ 14 →
    mvPolynomialCoeffNorm hPos13 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    exists_injective_family_of_distinct_fibers.vars ⊆ lowerIndexFinset z → exists_injective_family_of_distinct_fibers.totalDegree ≤ δ ^ 43 → mvPolynomialCoeffNorm exists_injective_family_of_distinct_fibers ≤ 2 ^ (δ ^ 892) → HasEliminatingCombination z hPos13 exists_injective_family_of_distinct_fibers →
      ∃ α β' : TenVarPoly, α.vars ⊆ lowerIndexFinset z ∧ β'.vars ⊆ lowerIndexFinset z ∧ α * hPos13 + β' * exists_injective_family_of_distinct_fibers ≠ 0 ∧
        (α * hPos13 + β' * exists_injective_family_of_distinct_fibers).vars ⊆ lowerIndexFinset (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * hPos13 + β' * exists_injective_family_of_distinct_fibers).totalDegree ≤ δ ^ 62 ∧
        mvPolynomialCoeffNorm α ≤ 2 ^ (δ ^ 1530) ∧ mvPolynomialCoeffNorm β' ≤ 2 ^ (δ ^ 1530) ∧
        mvPolynomialCoeffNorm (α * hPos13 + β' * exists_injective_family_of_distinct_fibers) ≤ 2 ^ (δ ^ 1530)

def WittHenselTaylorTailBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.TaylorCongruence w y q (T' + μ) →
      Core.adicAbs2 w (((T' + μ).factorial : F) * aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (scaledTaylorTail μ (T' + μ) c).eval₂ (ev (jInvariantFromQR y q)) (q 0 - y 0)) ≤
        Core.adicAbs2 w (q 0 - y 0) ^ T'

def EliminationPolynomialAdicBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → TenVarPoly), (∀ i, aeval ξ (lam i) = jInvariantFromQR y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      homogenizedEval5 weightAt ξ ((q 0 - y 0) ^ μ) (aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c)) = 0 →
      Core.adicAbs2 w (((T' + μ).factorial : F) * aeval (jInvariantFromQR y q) (combinedTaylorRemainder μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (scaledTaylorTail μ (T' + μ) c).eval₂ (ev (jInvariantFromQR y q)) (q 0 - y 0)) ≤
        Core.adicAbs2 w (q 0 - y 0) ^ T' →
      Core.adicAbs2 w (((combinedEliminationPolynomial lam μ T' c N weightAt α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.adicAbs2 w (q 0 - y 0) ^ T'

def BoundedKernelTestConstruction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → TenVarPoly), 1024 ≤ K → K ≤ δ → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly), c ≤ 3 * δ ^ 24 →
      IsLeadingNonconstant w (N.coeff 0) → N.natDegree ≤ eliminationOrder δ →
      (∀ i, (N.coeff i).vars ⊆ lowerIndexFinset z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        mvPolynomialCoeffNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (weightAt.coeff n).vars ⊆ lowerIndexFinset z) → (∀ n ≤ weightAt.natDegree, (weightAt.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ lowerIndexFinset z → β'.vars ⊆ lowerIndexFinset z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      mvPolynomialCoeffNorm α ≤ 2 ^ (δ ^ 1530) → mvPolynomialCoeffNorm β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * weightAt.leadingCoeff).vars ⊆ lowerIndexFinset (z - 1) →
      0 < (α * N.coeff 0 + β' * weightAt.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * weightAt.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' D_one_pos : ℕ, 1 ≤ D_one_pos ∧ T' = K * D_one_pos ∧ T' ≤ δ ^ 673 ∧
        ∃ IsTrivialOn : TenVarPoly, IsTrivialOn ≠ 0 ∧ IsTrivialOn.vars ⊆ lowerIndexFinset z ∧ IsTrivialOn.totalDegree ≤ D_one_pos ∧
          KernelTestBounds (bind₁ (shearInverse2 w c1) IsTrivialOn) (degreeBound22 δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.adicAbs2 p (((combinedEliminationPolynomial lam (finalDegreeBound δ) T' c N weightAt α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.adicAbs2 p (q 0 - y 0) ^ T' →
            Core.adicAbs2 p (aeval ξ IsTrivialOn) ≤ Core.adicAbs2 p (q 0 - y 0) ^ T'

def KernelTestAdicSumBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → TenVarPoly), IsBoundedLinearCoordChange δ lam mu → (∀ i, aeval ξ (lam i) = jInvariantFromQR y q i) →
    ∀ (K D_one_pos T' : ℕ) (IsTrivialOn : TenVarPoly) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ D_one_pos → T' = K * D_one_pos → IsTrivialOn.totalDegree ≤ D_one_pos → KernelTestBounds IsTrivialOn (degreeBound22 δ) →
      aeval ξ IsTrivialOn ≠ 0 → (∀ w ∈ S, Core.adicAbs2 w (aeval ξ IsTrivialOn) ≤ Core.adicAbs2 w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.adicAbs2 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.jointHeightCoordinates y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (degreeBound22 δ : ℝ)

def HeightBoundStatement3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → TenVarPoly),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m → NoSmallRelations z δ ξ →
      (∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ) →
        affineHeight2 (y 0) ≤ (Core.towerBound4 K : ℝ) ∨ Core.holdsAfterForwardStep y (Core.towerBound4 K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.towerBound4 K, Core.TaylorCongruence w y q T) →
            ∑ w ∈ S, Real.log (Core.adicAbs2 w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.jointHeightCoordinates y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.towerBound4 K : ℝ)

theorem core_of_presentation_and_bounds (h2 : EuclideanPlane) (h5 : HeightBoundStatement3) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, hzMem, hDeltaPos, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (jInvariantFromQR y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m hzMem hDeltaPos hS hG hlm hm

end

end CyclicIsogenyBounds.X
