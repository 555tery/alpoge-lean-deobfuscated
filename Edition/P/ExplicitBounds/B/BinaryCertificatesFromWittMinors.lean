/- Reading edition
Combines a homogeneous binary certificate degree bound with signed Witt minor identities
and auxiliary estimates to obtain a bounded certificate involving two minors.
-/

import P.ExplicitBounds.W.WittPolynomialAuxiliaryFiltrationLemmas
import P.ExplicitBounds.G.GenericWittSpecializationWeights
import P.ExplicitBounds.W.WittSignedMinorIdentities
import P.ExplicitBounds.W.WittMinimalWeightDerivativeEvaluation
import P.ExplicitBounds.W.WittPairCoefficientWeightDecomposition
import P.ExplicitBounds.B.BinaryWittPolynomialElimination

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
theorem certificateDegreeBound : FrobeniusHomogeneousInDerivIdeal := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : ArithBounds.RothTheorem2.polynomialCertificateDegreeBound (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    ArithBounds.RothTheorem2.binary_witt_homogeneous_elimination (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem bounded_binary_minor_certificate : SignedMinorReductionStatement :=
    binary_reduction_assembly certificateDegreeBound generic_specialization_filtration
    witt_signed_minor_properties min_weight_coeff_eval_pair_derivative pair_coeff_weight_and_nonvanishing

end ArithBounds.SubspaceTheorem2
