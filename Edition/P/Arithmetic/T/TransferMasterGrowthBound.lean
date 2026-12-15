/- Reading edition
Defines a common power bound for transfer complexity and states how its growth estimates
combine with regularity, counting and specialization hypotheses.
-/

module
public import P.Arithmetic.E.EvaluationTupleTransferAssembly

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One

def masterBound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def ExplicitBoundGate : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + agreementSizeBound N s' W ≤ masterBound a g ∧ certificateHeightBound N g W D l' ≤ masterBound a g ∧
    2 * (transferPolynomialSizeBound N g W D l' + 1) * (agreementSizeBound N s' W * certificateHeightBound N g W D l' +
        1) ≤ masterBound a g ∧
    agreementCountBound N s' W + 3 * (N + 1) ^ 2 + 4 ≤ masterBound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ masterBound a g ∧
    masterBound a g ≤ baseGrowth a g

def ColumnExchangeModelConstructionReduction : Prop := LiftedEquationsBoundedAndRegular → RequiredCoordinateBounds →
    ExistsNonzeroMinorOfSpanningRows → AdmissibleFiniteness → ModelTransferOfBoundedVanishing → ExplicitBoundGate →
  ColumnExchangeModelReduction

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
