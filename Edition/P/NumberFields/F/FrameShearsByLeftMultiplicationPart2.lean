/- Reading edition
Represents a row addition as left multiplication by a determinant-one matrix and transfers
the base shear identity to arbitrary admissible frames.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace AdmissibleRowAdditionInvariance

def rowShearMatrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_rowShearMatrix {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (rowShearMatrix α γ c).det = 1 := by
  have hSingleEqIdentityRow : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold rowShearMatrix
  rw [hSingleEqIdentityRow α, hSingleEqIdentityRow γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRow_eq_rowShearMatrix_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = rowShearMatrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [rowShearMatrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end AdmissibleRowAdditionInvariance

theorem admissible_row_addition_invariance : AdmissibleRowAdditionInvariance := by
  intro hN hSqrtBound hSB p _ _ W n ζ ξ κ hn hp hex hPushforward hT hU A σ _ _ _ _ Z w a α γ i χ hPowNeZero fibreInterpInt hw hComp
  rw [AdmissibleRowAdditionInvariance.updateRow_eq_rowShearMatrix_mul]
  refine hSqrtBound hN p W n ζ ξ κ hn hp hex hPushforward hT (AdmissibleRowAdditionInvariance.rowShearMatrix α γ ((p :
      ResidueClosureWittVectors p) ^ i * χ)) a ?_ ?_ Z w fibreInterpInt hw
  · rw [AdmissibleRowAdditionInvariance.det_rowShearMatrix hPowNeZero]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hPushforward hT hU E a α γ i χ hPowNeZero hE hComp

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
