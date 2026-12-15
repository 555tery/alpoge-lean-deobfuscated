/- Reading edition
Proves that weighted tangent minor height dominates point height in tangent dimension zero
by recovering each coordinate as a logarithmic determinant.
-/

import P.Arithmetic.L.LogDerivativePairingStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open Height

namespace LogHeightLeTangentMinorNoTangents

theorem weighted_minor_fin_one {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    weightedMinor Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold weightedMinor
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end LogHeightLeTangentMinorNoTangents

theorem log_height_le_tangent_height_zero : LogHeightLeTangentMinorNoTangents := by
  intro F τ _ _ _ Λ z y
  unfold weightedTangentMinorHeight
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => weightedMinor Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (LogHeightLeTangentMinorNoTangents.weighted_minor_fin_one Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
