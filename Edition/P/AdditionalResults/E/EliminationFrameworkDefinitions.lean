/- Reading edition
Defines the shared framework for a ten-variable elimination argument. It covers index
sets, leading-variable polynomial conditions, bounded linear coordinate changes, generic
models with derivations and valuations, and the chain of statements to be proved.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

open MvPolynomial CyclicIsogenyBounds.G

noncomputable section

def indicesLe {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def upperIndices {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def lowerIndexFinset (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def lowerIndexSet (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def rho2 (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def degreeBound22 (δ : ℕ) : ℕ := δ ^ 20000

def finalDegreeBound (δ : ℕ) : ℕ := δ ^ 28

def valuationBound (δ : ℕ) : ℕ := δ ^ 27

def eliminationOrder (δ : ℕ) : ℕ := 11 ^ 10 * rho2 δ

def IsLeadingInVar {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ indicesLe j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def IsLeadingNonconstant {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  IsLeadingInVar j m ∧ 0 < m.totalDegree

def shearMap {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def shearInverse2 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def jInvariantFromQR {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def IsSplitGadget (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → IsLeadingNonconstant j (m j) ∧ (m j).totalDegree ≤ δ ∧ mvPolynomialCoeffNorm (m j) ≤ 2 ^ (δ ^ 2)

def IsBoundedLinearCoordChange (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ mvPolynomialCoeffNorm (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def IsEliminationSetup {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ IsBoundedLinearCoordChange δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ IsSplitGadget z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def NoSmallRelations {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ lowerIndexFinset z → KernelTestBounds G (degreeBound22 δ) → aeval ξ G ≠ 0

section IdealSpan2

variable {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField]

def baseSubalgebra (z : ℕ) (η : Fin 10 → ValuedField) : Subalgebra ℚ ValuedField := Algebra.adjoin ℚ (η '' lowerIndexSet z)

def baseField5 (z : ℕ) (η : Fin 10 → ValuedField) : IntermediateField ℚ ValuedField :=
  IntermediateField.adjoin ℚ (η '' lowerIndexSet z)

def predecessorField (z : ℕ) (η : Fin 10 → ValuedField) : IntermediateField ℚ ValuedField :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def firstHalfEval (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) : Fin 5 → ValuedField :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def secondBlockPoint (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) : Fin 5 → ValuedField :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def firstCoordGap (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) : ValuedField :=
  secondBlockPoint lam η 0 - firstHalfEval lam η 0

def IsGenericModel {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (baseSubalgebra z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (baseField5 z η) ValuedField ∧ Module.finrank (baseField5 z η) ValuedField ≤ rho2 δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def IsDualDerivationOn (z : ℕ) (η : Fin 10 → ValuedField) (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def jacobianProduct (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ upperIndices z, pderiv j (m j)

def jacobianDiscrProduct (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) : ValuedField :=
  aeval η (jacobianProduct z m) * aeval (firstHalfEval lam η) (qCubeSubRSquare ℤ) * aeval (secondBlockPoint lam η) (qCubeSubRSquare ℤ)

def Frame2 (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (k : ℕ) : Set ValuedField :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / jacobianDiscrProduct z lam m η ^ k}

end IdealSpan2

def firstBlockVariable (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def secondBlockVariable (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def taylorRemainderPoly (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * secondBlockVariable i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ firstBlockVariable ((D ℤ)^[j] (X i)) * (secondBlockVariable 0 - firstBlockVariable 0) ^ j

def ShearMakesLeading : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ indicesLe j →
    ∀ (L : Type) [Field L] [CharZero L] (relativeMass : L) (l1 : Fin n → L),
      (relativeMass ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          relativeMass + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          IsLeadingInVar j (bind₁ (shearMap j c) G)

def ShearPreservesBounds : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (shearMap j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (shearInverse2 j c) H).totalDegree = H.totalDegree ∧
    mvPolynomialCoeffNorm (bind₁ (shearMap j c) H) ≤ mvPolynomialCoeffNorm H * (b + 1) ^ H.totalDegree ∧
    mvPolynomialCoeffNorm (bind₁ (shearInverse2 j c) H) ≤ mvPolynomialCoeffNorm H * (b + 1) ^ H.totalDegree ∧
    bind₁ (shearMap j c) (bind₁ (shearInverse2 j c) H) = H ∧
    bind₁ (shearInverse2 j c) (bind₁ (shearMap j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (IsLeadingInVar j' H → IsLeadingInVar j' (bind₁ (shearMap j c) H)) ∧
        pderiv j' (bind₁ (shearMap j c) H) = bind₁ (shearMap j c) (pderiv j' H)

def EuclideanPlane : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsEliminationSetup x z δ ξ lam mu m ∧ NoSmallRelations z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → mvPolynomialCoeffNorm (m j) ≤ 2 ^ δ) ∧
          ∀ i, mvPolynomialCoeffNorm (lam i) ≤ 2 ^ δ ∧ mvPolynomialCoeffNorm (mu i) ≤ 2 ^ δ

def GenericModelExists : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → IsEliminationSetup x z δ ξ lam mu m →
      ∃ (ValuedField : Type) (_ : Field ValuedField) (_ : CharZero ValuedField) (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η

def GenericModelShearTransfer : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → IsGenericModel z δ ξ m η →
      IsGenericModel z δ (fun i => aeval ξ (shearInverse2 j c i)) (fun i => bind₁ (shearMap j c) (m i))
        (fun i => aeval η (shearInverse2 j c i))

def RationalAuxiliaryPolynomialExists : Prop :=
  ∀ (n z0 T' ω D_one_pos : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → IsLeadingNonconstant j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D_one_pos) →
    T' * (∏ j ∈ upperIndices (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D_one_pos + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ D_one_pos + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upperIndices (n := n) z0, A j * Rel j).coeff i = 0

def IntegralAuxiliaryPolynomialExists : Prop :=
  ∀ (n z0 T' ω D_one_pos h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → IsLeadingNonconstant j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ D_one_pos) →
    (∀ ι, mvPolynomialCoeffNorm (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvPolynomialCoeffNorm ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ upperIndices (n := n) z0, ((Rel j).coeff 0).totalDegree) * (D_one_pos + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let cardBound := Fintype.card I + n * T' * (D_one_pos + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (cardBound * (2 * h + cardBound))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D_one_pos + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (cardBound * (2 * h + cardBound))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ upperIndices (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def eliminationUnknownCount (z δ γ : ℕ) : ℕ := (eliminationOrder δ * γ + 1) ^ z * (eliminationOrder δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def eliminationHeightBound2 (z δ γ β : ℕ) : ℕ := 2 ^ (eliminationUnknownCount z δ γ * (2 * (β * eliminationOrder δ) + eliminationUnknownCount z δ γ))

def IntegralEliminationExists : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → IsSplitGadget z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → mvPolynomialCoeffNorm u ≤ 2 ^ β → mvPolynomialCoeffNorm v ≤ 2 ^ β →
      ∃ b : Fin (eliminationOrder δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ lowerIndexFinset z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (eliminationHeightBound2 z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (eliminationOrder δ + 1), b i * u ^ (eliminationOrder δ - i.val) * v ^ i.val = ∑ j ∈ upperIndices z, A j * m j

def AlgebraicRelationOverBase : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → IsSplitGadget z δ m → IsGenericModel z δ ξ m η →
    v.totalDegree ≤ γ → mvPolynomialCoeffNorm v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (eliminationOrder δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ lowerIndexFinset z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (eliminationHeightBound2 z δ γ β : ℤ)) ∧
        ∑ i : Fin (eliminationOrder δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def ValuationUpperBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → IsSplitGadget z δ m → IsGenericModel z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def TranscendentalValuationBound : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsAdaptedValuation (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def GenericNonvanishing : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m → NoSmallRelations z δ ξ →
    ∀ (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (η : Fin 10 → ValuedField), IsGenericModel z δ ξ m η →
      aeval (firstHalfEval lam η) (inverseScaleRelation ℤ) = 0 ∧ aeval (secondBlockPoint lam η) (inverseScaleRelation ℤ) = 0 ∧ firstCoordGap lam η ≠ 0 ∧
        aeval (firstHalfEval lam η) (qCubeSubRSquare ℤ) ≠ 0 ∧ aeval (secondBlockPoint lam η) (qCubeSubRSquare ℤ) ≠ 0 ∧ aeval η (jacobianProduct z m) ≠ 0

def DualDerivationsExistUnique : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField),
    IsGenericModel z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ ValuedField ValuedField, IsDualDerivationOn z η d i

def DerivationDenominatorBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10),
    1 ≤ δ → IsSplitGadget z δ m → IsGenericModel z δ ξ m η → aeval η (jacobianProduct z m) ≠ 0 → i.val < z → IsDualDerivationOn z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (jacobianProduct z m) * d (η j) = aeval η G

def FiltrationClosedUnderDerivations : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField),
    1 ≤ δ → IsBoundedLinearCoordChange δ lam mu → IsSplitGadget z δ m → IsGenericModel z δ ξ m η → jacobianDiscrProduct z lam m η ≠ 0 →
      (∀ k, (0 : ValuedField) ∈ Frame2 z δ lam m η k ∧
        ∀ φ ψ, φ ∈ Frame2 z δ lam m η k → ψ ∈ Frame2 z δ lam m η k →
          φ + ψ ∈ Frame2 z δ lam m η k ∧ -φ ∈ Frame2 z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ Frame2 z δ lam m η k → ψ ∈ Frame2 z δ lam m η k' → φ * ψ ∈ Frame2 z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → Frame2 z δ lam m η k ⊆ Frame2 z δ lam m η k') ∧
      (∀ (d : Derivation ℚ ValuedField ValuedField) (i : Fin 10), i.val < z → IsDualDerivationOn z η d i →
        ∀ k φ, φ ∈ Frame2 z δ lam m η k → d φ ∈ Frame2 z δ lam m η (k + 2))

def FiltrationValuationBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → IsBoundedLinearCoordChange δ lam mu → IsSplitGadget z δ m → IsGenericModel z δ ξ m η →
    jacobianDiscrProduct z lam m η ≠ 0 →
    ∀ (nu : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField), IsAdaptedValuation (κ := predecessorField z η) (η w) nu π →
      ∀ φ ∈ Frame2 z δ lam m η 20, φ ≠ 0 →
        ((-(valuationBound δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((valuationBound δ : ℕ) : ℤ) : WithTop ℤ)

def HeightBoundFromDerivations : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (ValuedField : Type) [Field ValuedField] [CharZero ValuedField]
    (η : Fin 10 → ValuedField) (d : Fin 10 → Derivation ℚ ValuedField ValuedField),
    1024 ≤ δ → IsEliminationSetup (jInvariantFromQR y q) z δ ξ lam mu m → IsGenericModel z δ ξ m η →
    (∀ i : Fin 10, i.val < z → IsDualDerivationOn z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (firstHalfEval lam η 0) = 0) →
      affineHeight2 (y 0) ≤ (degreeBound22 δ : ℝ)

end

end CyclicIsogenyBounds.E
