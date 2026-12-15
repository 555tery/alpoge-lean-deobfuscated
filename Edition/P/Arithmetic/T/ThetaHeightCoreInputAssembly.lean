/- Reading edition
Combines quantitative Witt estimates, coefficient bounds, auxiliary polynomial
constructions, and the remaining core hypotheses to derive the target theta height
statement.
-/

module
public import P.Arithmetic.C.CriterionImplicationChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open ArithmeticCore

theorem theta_height_of_core_inputs {importedConstantSizeC : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction importedConstantSizeC)
    (hDense3 : LatticeDualEstimate) (hIndependence : LatticeIndependenceOfDual) (hMinimal : basisImpliesScaledBasis)
    (hGood7 : ArithmeticCore.UniformSelection.SplitGadget.QuantitativeInputs) (hAlg : ArithmeticCore.UniformSelection.SplitGadget.wittSubspaceFromQuantitativeInputs) (hSelect4 : ArithmeticCore.UniformSelection.SplitGadget.integerVanishingFromWittInputs)
    (hPAux2 : ArithmeticCore.UniformSelection.SplitGadget.rationalBoundFromIntegerVanishing) (exists_bound5 : rationalImpliesAlgebraicCriterion)
    (hAuxiliaryPolynomials : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ArithmeticCore.UniformSelection.AuxVar.AuxiliaryPolynomials p K)
    (hCol : algebraicImpliesModelCriterion) (hUniformAbc : TangentMinorDerivedBounds) : StatementData.UniformNumberFieldAbc :=
  hUniformAbc (hCol hAuxiliaryPolynomials (exists_bound5 (hPAux2 hGood7 (hSelect4 (uniform_prime_selection_of_models hM hC) (hMinimal (hIndependence hDense3)) hGood7 (hAlg hGood7)))))

end ArithmeticCore.UniformSelection.Core
