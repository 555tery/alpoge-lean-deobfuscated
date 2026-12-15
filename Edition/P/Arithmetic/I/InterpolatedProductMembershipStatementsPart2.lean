/- Reading edition
States the inductive membership step for interpolated products and the proposition that
their Frobenius lifts satisfy uniform and coordinatewise weighted bounds for every
intermediate index.
-/

module
public import P.Arithmetic.A.AuxiliaryIdealAndEmbeddingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

def InterpolatedProductStep : Prop := frobeniusRelationsMembership → copyEmbeddingProperties → boundedMonomialDecomposition →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → annihilatingPolynomialDegreeBound d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : WittSplittingData p (PrimeCoordinates.PrimeFieldClosure p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    wittFrobeniusSubstitution p (constraintDepth d r m) _ (stageProduct2 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {(∏ i, wittFrobeniusSubstitution p (constraintDepth d r m) (PrimeCoordinates.PrimeFieldClosure p) (X (Constraint.denominatorVar, i))) ^ stageVanishingOrder d q s l m κ (j + 1)} ⊔
        productRelationSpace p (PrimeCoordinates.PrimeFieldClosure p) d r m k (L.differenceChartEquations r (numeratorPower q m)) ⊔
        Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (constraintDepth d r m) _ (stageProduct2 (PrimeCoordinates.PrimeFieldClosure p) d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ j)}) *
      weightAtMost p (constraintDepth d r m) _ 1 ((annihilatingPolynomialDegreeBound d q r s l m κ / 2 : ℕ) : ℝ)

def InterpolatedProductWeightBound : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      wittFrobeniusSubstitution p (constraintDepth d r m) K (stageProduct2 K d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ j) ∈
              weightAtMost p (constraintDepth d r m) K 1 (annihilatingPolynomialDegreeBound d q r s l m κ : ℝ) ∧
        wittFrobeniusSubstitution p (constraintDepth d r m) K (stageProduct2 K d r (initialNumeratorDegree q s l m) (stageVanishingOrder d q s l m κ) h δ j) ∈
          weightAtMost p (constraintDepth d r m) K (fun x => τ x.1) (stageThreshold d q r s l m κ τ j)

end ArithmeticCore.Gadget.MonicPolynomialData
