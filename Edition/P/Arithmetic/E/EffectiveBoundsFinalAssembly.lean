/- Reading edition
Bundles the nine auxiliary reduction steps into one structure, then combines them with the
prerequisites and the weak and strong explicit statements to prove the explicit effective
inequalities.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.V.ValuationDerivationBoundProof
public import P.Arithmetic.I.IntegralityTransferThroughSubalgebras
public import P.Arithmetic.D.DerivationRestrictionToSubfields
public import P.Arithmetic.I.IntegralClosureModelStep
public import P.Arithmetic.T.TranscendentalStepExtension
public import P.Arithmetic.T.TranscendenceBasisModelConstruction
public import P.Arithmetic.U.UnitLogarithmicDerivativeIntegrality
public import P.Arithmetic.G.GaussianRankFromModels
public import P.Arithmetic.H.HeightResultsTransferAcrossLifts

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights

theorem slope_one_ingredients : AuxiliaryParameterEstimates :=
  ⟨valuation_derivation_bound, pole_to_criterion, criterion_drop_finiteness, criterion_to_closure_step, transcendental_step_extension, transcendence_basis_model_exists, unit_logDeriv_step,
    gaussian_rank_step, height_results_transfer⟩

theorem explicit_inequalities_hold (k : CountingPrerequisites) (weak : ComputableHeightAndCountBounds) (sharp_inequalities_and_all_degrees : EffectiveHeights.AbcCriteria) (w : WeakExplicitBoundStatement) (e : StrongExplicitBoundStatement) : ExplicitInequalities2 :=
  explicit_atlas_bounds_holds k slope_one_ingredients weak sharp_inequalities_and_all_degrees w e

end ArithmeticCore.EffectiveDerivationBounds
