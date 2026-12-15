/- Reading edition
Derives the cut out in weight property from the norm and mean axioms, using finite
dimensionality of spaces with Galois orthonormal bases and a finite approximation of
greatest lower bounds.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.C.CovolumeBasicFacts

namespace ArithmeticCore.ValuedFunctionFields.Pair

theorem cut_out_in_weight_of_axioms : SubspaceDegreeEstimatesOfValuationFacts := by
  intro hA
  unfold SubspaceDegreeEstimates
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := CovolumeBasics.finite_dimensional_of_admissible hν
  exact ⟨fun a ε hε ha hW => CovolumeBasics.exists_subspace_of_nonpos_degrees hε ha hW,
    fun ν' a hν' hle hN => CovolumeBasics.isSlopeBounded_of_norm_le hA hB hν hν' hle hN,
    fun a h => CovolumeBasics.degree_le_finrank_mul_of_pointwise_bound hA hB hν h, CovolumeBasics.degree_bot5 hA hB ν⟩

end ArithmeticCore.ValuedFunctionFields.Pair
