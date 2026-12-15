/- Reading edition
Formulates degree estimates, relation embeddings, factorization conditions and successive
membership statements for deriving null submodule membership of the final interpolated
product.
-/

import P.Arithmetic.A.AuxiliaryCopiesAndInterpolationData

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

def requiredDegreeBounds : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < requiredDegree d r s l m κ ∧ κ < requiredDegree d r s l m κ ∧ auxiliaryWeightBound r s l m ≤ requiredDegree d r s l m κ

def frobeniusRelationsMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  wittFrobeniusSubstitution p (auxVarDepth r m) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (map (Int.castRingHom _) (rel r j)) ∈ auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k

def copyEmbeddingProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k).map (wittCoordinateInclusion p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m i).toLinearMap ≤
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k ∧
    (∀ f : MvPolynomial (AuxVar2 r) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), wittCoordinateInclusion p _ d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) _ f) =
      wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : AuxVar2 r → ℝ) (x : ℝ) (Q : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)), Q ∈ weightAtMost p (auxVarDepth r m) _ τ x →
      wittCoordinateInclusion p _ d r m i Q ∈ weightAtMost p (copiedAuxVarDepth d r m) _ (fun y => τ y.1) x

def auxiliaryEvaluationFactorization : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ hasSizeBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ CoordinateFamily : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m),
    ev (p := p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m) P =
      (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ unitFactorExponent r s l m * CoordinateFamily ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.prodA}) ((baseMultiplicity m * (l + s) : ℕ) : ℝ) ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.base_specialization}) ((baseMultiplicity m * (l + s) : ℕ) : ℝ) ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.unitA}) ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 {AuxVar2.unitB}) ((baseMultiplicity m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) _ (indicatorWeight2 ({AuxVar2.prodA, AuxVar2.base_specialization, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) 0

def factoredQuotientMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)))
  (CoordinateFamily : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (auxVarDepth r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → auxiliaryWeightBound r s l m ≤ k →
  P ∈ hasSizeBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (constantDepth 2 (m + 1)) (auxiliaryWittPair p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m) P =
      (frobeniusLiftVar p _ r m AuxVar2.unitA * frobeniusLiftVar p _ r m AuxVar2.unitB) ^ unitFactorExponent r s l m * CoordinateFamily →
  CoordinateFamily ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {frobeniusLiftVar p _ r m AuxVar2.energy ^ (baseMultiplicity m * (l - (2 * s + 1)))} ⊔
    auxRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) r m k) * weightAtMost p (auxVarDepth r m) _ 1 (auxiliaryWeightBound r s l m)

def MainMembershipStatement : Prop := requiredDegreeBounds → frobeniusRelationsMembership → copyEmbeddingProperties → auxiliaryEvaluationFactorization → factoredQuotientMembership →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → requiredDegree d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  wittFrobeniusSubstitution p _ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) h ∈ auxiliaryProductSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : AuxVar2 r → ℝ, (∀ x, 0 ≤ τ x) →
  wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ 0) ∈
    (relationNullSubmodule p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k τ (indicatorWeight d r s l m κ τ) (dyadicPairEntry d s l m κ) 1 ⊔
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k) * weightAtMost p (copiedAuxVarDepth d r m) _ 1 ((requiredDegree d r s l m κ / 2 : ℕ) : ℝ)

def boundedMonomialDecomposition : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (AuxVar2 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (AuxVar2.c, i) ^ δ * X (AuxVar2.m, i) ^ G =
      polynomialCopy K d r h i * Q₁ + X (AuxVar2.c, i) ^ G * Q₂ + indexedRelation K d r 4 i * Q₃ + indexedRelation K d r 5 i * Q₄

def interpolatedProductStepMembership : Prop := frobeniusRelationsMembership → copyEmbeddingProperties → boundedMonomialDecomposition →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → requiredDegree d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ (j + 1)) ∈
    (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {(∏ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (X (AuxVar2.c, i))) ^ degreeStepFactor d κ (j + 1)} ⊔
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k ⊔
      Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ j)}) *
    weightAtMost p (copiedAuxVarDepth d r m) _ 1 ((requiredDegree d r s l m κ / 2 : ℕ) : ℝ)

def interpolatedProductWeightBounds : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : AuxVar2 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ j) ∈ weightAtMost p (copiedAuxVarDepth d r m) _ 1 (requiredDegree d r s l m κ : ℝ) ∧
  wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (stageProduct2 (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r h κ δ j) ∈
    weightAtMost p (copiedAuxVarDepth d r m) _ (fun x => τ x.1) (indicatorWeight d r s l m κ τ j)

def iteratedNullMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k levelStepCount : ℕ) (τ : AuxVar2 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (copiedAuxVarDepth d r m)), 1 ≤ d → 2 * levelStepCount ≤ k →
  F 0 ∈ (relationNullSubmodule p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k τ γ g 1 ⊔ copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k) *
    weightAtMost p (copiedAuxVarDepth d r m) _ 1 (levelStepCount : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {(∏ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) _ (X (AuxVar2.c, i))) ^ g (j + 1)} ⊔
      copiedRelationSpace p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k ⊔ Submodule.span (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) {F j}) * weightAtMost p (copiedAuxVarDepth d r m) _ 1 (levelStepCount : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ weightAtMost p (copiedAuxVarDepth d r m) _ 1 (k : ℝ) ∧ F j ∈ weightAtMost p (copiedAuxVarDepth d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ relationNullSubmodule p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m k τ γ g (d + 1)

def finalInterpolatedProductFormula : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  stageProduct2 K d r h κ δ d = ∏ i, X (AuxVar2.c, i) ^ finalCExponent d κ δ i * X (AuxVar2.m, i) ^ finalMExponent d κ i

end ArithmeticCore.A
