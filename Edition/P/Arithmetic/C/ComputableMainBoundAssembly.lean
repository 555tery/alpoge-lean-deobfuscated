/- Reading edition
Combines computability of input bound functions with integer vanishing, number-field
reduction, threshold, and Witt nonvanishing hypotheses to prove the existence of a
computable main bound.
-/

import P.Arithmetic.C.ComputabilityOfCombinedParameterFunction

namespace ArithmeticCore.D

theorem computable_main_bound_of_inputs {B importedBlockSize : ℕ → ℕ} {coeffBound6 : ℕ → ℕ → ℕ → ℕ} (hE : combinedParameterComputability) (modelInst : Computable B)
    (hBlockComputable : Computable importedBlockSize) (cc : Computable fun q : ℕ × ℕ × ℕ => coeffBound6 q.1 q.2.1 q.2.2) (hB : uniformIntegerVanishing B)
    (hO : numberFieldVanishingReduction importedBlockSize) (hF : HeightBoundStatement coeffBound6) (hA : AuxPolynomialModPStatement) (hP : EmbeddingProductNonvanishingStatement) : computableWeightedCurveHeightBound :=
  ⟨HasBoundedAlgebraicRelation4 B importedBlockSize coeffBound6, hE B importedBlockSize coeffBound6 modelInst hBlockComputable cc, bounds_of_block_size hB hO hF hA hP⟩

end ArithmeticCore.D
