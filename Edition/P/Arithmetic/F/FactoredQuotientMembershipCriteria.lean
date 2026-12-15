/- Reading edition
Defines the Witt shears and support criterion, then combines factorization, cancellation
and weight bounds to establish the required membership of the auxiliary quotient.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

def auxTensorSum (r : ℕ) : MvPolynomial (AuxVar2 r) ℤ := scale2 r 0 * (scale2 r 2 * X (AuxVar2.q 1) + X AuxVar2.unitB ^ r * scale2 r 1 * X (AuxVar2.q 2))
def auxTensorDifference (r : ℕ) : MvPolynomial (AuxVar2 r) ℤ := scale2 r 1 * (scale2 r 2 * X (AuxVar2.q 0) - X AuxVar2.unitA ^ r * scale2 r 0 * X (AuxVar2.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def additiveCorrection : CoordPolynomial K (auxVarDepth r m) →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  ev (p := p) K (auxVarDepth r m) fun y => if y = AuxVar2.prodA then wittVariables p (auxVarDepth r m) K AuxVar2.prodA + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r)
    else if y = AuxVar2.base_specialization then wittVariables p (auxVarDepth r m) K AuxVar2.base_specialization + aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r) else wittVariables p (auxVarDepth r m) K y
def productShiftEnd : CoordPolynomial K (auxVarDepth r m) →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  ev (p := p) K (auxVarDepth r m) fun y => if y = AuxVar2.prodA then wittVariables p (auxVarDepth r m) K AuxVar2.prodA - aeval (wittVariables p (auxVarDepth r m) K) (auxTensorSum r)
    else if y = AuxVar2.base_specialization then wittVariables p (auxVarDepth r m) K AuxVar2.base_specialization - aeval (wittVariables p (auxVarDepth r m) K) (auxTensorDifference r) else wittVariables p (auxVarDepth r m) K y
end

def auxZeroCoord {r m : ℕ} (y : AuxVar2 r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

def shearedSupportCondition (p r s l m : ℕ) (a : WittMultiIndex (auxVarDepth r m)) : Prop :=
  1 ≤ indexWeight p (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex r j →
      (AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex r j - 1) * (baseMultiplicity m * (l - (2 * s + 1))) * p ^ m ≤ a (auxZeroCoord (AuxVar2.u v j))

def wittShearProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (X ⟨(AuxVar2.prodA, j), hj⟩) = (wittRelationValues2 p _ r m 0).coeff j ∧
    productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (X ⟨(AuxVar2.base_specialization, j), hj⟩) = (wittRelationValues2 p _ r m 1).coeff j) ∧
  (∀ (y : AuxVar2 r) (j : ℕ) (hj : j < m + 1), y ≠ AuxVar2.prodA → y ≠ AuxVar2.base_specialization →
    productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)), 0 ≤ x → Q ∈ weightAtMost p (auxVarDepth r m) _ 1 x →
    productShiftEnd p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q ∈ weightAtMost p (auxVarDepth r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)), 0 ≤ y → Q ∈ weightAtMost p (auxVarDepth r m) _ 1 x →
    Q ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) y →
    additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q ∈ weightAtMost p (auxVarDepth r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) y

def shearedQuotientSupport : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)))
  (CoordinateFamily : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ hasSizeBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m) P =
      (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ unitFactorExponent r s l m * CoordinateFamily →
  ∀ a ∈ (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m CoordinateFamily).support, shearedSupportCondition p r s l m a

def membershipOfShearedSupport : Prop := frobeniusRelationsMembership → wittShearProperties → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)),
  2 ≤ r → 2 * s + 1 ≤ l → auxiliaryWeightBound r s l m ≤ k →
  Q ∈ weightAtMost p (auxVarDepth r m) _ 1 (((r + 1) * (2 * baseMultiplicity m * (l + s)) : ℕ) : ℝ) →
  Q ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) ((2 * baseMultiplicity m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (additiveCorrection p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m Q).support, shearedSupportCondition p r s l m a) →
  Q ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {frobeniusLiftVar p _ r m AuxVar2.energy ^ (baseMultiplicity m * (l - (2 * s + 1)))} ⊔
    auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) * weightAtMost p (auxVarDepth r m) _ 1 (auxiliaryWeightBound r s l m)

def combinedIndicatorWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (CoordinateFamily : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)),
  2 ≤ r → 2 * s + 1 ≤ l → CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA}) ((baseMultiplicity m * (l + s) : ℕ) : ℝ) →
  CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.base_specialization}) ((baseMultiplicity m * (l + s) : ℕ) : ℝ) →
  CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.unitA}) ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) →
  CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.unitB}) ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) →
  CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) 0 →
  CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ 1 (((r + 1) * (2 * baseMultiplicity m * (l + s)) : ℕ) : ℝ) ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA, AuxVar2.base_specialization}) ((2 * baseMultiplicity m * (l + s) : ℕ) : ℝ)

def unitFactorCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (CoordinateFamily liftB : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)),
  (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ g * CoordinateFamily = (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ g * liftB → CoordinateFamily = liftB

theorem factored_quotient_of_components (hR : frobeniusRelationsMembership) (hBound73 : wittShearProperties) (hLift44 : shearedQuotientSupport) (hA : membershipOfShearedSupport) (hF : auxiliaryEvaluationFactorization) (hAux43 : combinedIndicatorWeightBounds)
    (hU : unitFactorCancellation) : factoredQuotientMembership := by
  intro p _ r s l m k P CoordinateFamily hr hl hp hk hP hE
  obtain ⟨liftB, hSpec, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : CoordinateFamily = liftB := hU p r m (unitFactorExponent r s l m) CoordinateFamily liftB (hE.symm.trans hSpec)
  subst e
  obtain ⟨hFirst, hSecond⟩ := hAux43 p r s l m CoordinateFamily hr hl h1 h2 h3 h4 h5
  exact hA hR hBound73 p r s l m k CoordinateFamily hr hl hk hFirst hSecond (hLift44 p r s l m P CoordinateFamily hr hl hp hP hE)

end ArithmeticCore.A
