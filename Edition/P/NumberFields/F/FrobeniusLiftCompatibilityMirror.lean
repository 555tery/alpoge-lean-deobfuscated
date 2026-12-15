/- Reading edition
A second copy of the proof that the Frobenius lift preserves top and bottom, respects
intersections with matrix kernels and is compatible with images, packaged as one
compatibility statement.
-/

import P.NumberFields.V.VolumeAxiomReductionsCombined

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace frobeniusLiftCompat

variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lift_top2 : A.B.placeImage ℓ (⊤ : A.M.Sub ι) = (A.bracket2 ℓ).T.o.pow ι :=
  SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq (A.B.pure2 ℓ ⊤).1 SubmoduleGrowthTheory.saturated_origin_pow_growth_rate (A.B.pure2 ℓ ⊤).1.2.1 (by
    rw [(A.B.pure2 ℓ ⊤).2, SubmoduleGrowthTheory.growth_rate_base_pow, FiniteRankModel.dim_top, A.mass2, mul_one])

theorem lift_bot : A.B.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq SubmoduleGrowthTheory.saturated_bot_growth_rate (A.B.pure2 ℓ ⊥).1 bot_le
    (by rw [(A.B.pure2 ℓ ⊥).2, SubmoduleGrowthTheory.val_bot3, FiniteRankModel.dim_bot])).symm

theorem lift_kernel (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.placeImage ℓ (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) =
        A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
  rw [A.B.frobeniusLift_comap, lift_bot]

omit [Fintype ι] [Fintype κ] in
theorem univariateOver_intMatrixCast3 (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext k i
  simp [toFieldMatrix, intMatrixCast]

theorem frobeniusLift_map_le (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.placeImage ℓ S).map t ≤ A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) :=
  calc (A.B.placeImage ℓ S).map t = A.B.op ℓ (intMatrixCast (𝓞 A.F) t) (A.B.placeImage ℓ S) := (A.B.op_intMatrix ℓ t _).symm
    _ ≤ A.B.placeImage ℓ (S.map (toFieldMatrix (intMatrixCast (𝓞 A.F) t))) := A.B.op_sub ℓ _ S
    _ = A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) := by rw [univariateOver_intMatrixCast3]

end frobeniusLiftCompat

theorem frobeniusLift_compat : frobeniusLiftCompat := fun A ℓ _ _ _ _ t S =>
  ⟨frobeniusLiftCompat.lift_top2 A ℓ, frobeniusLiftCompat.lift_bot A ℓ, frobeniusLiftCompat.lift_kernel A ℓ t S,
      frobeniusLiftCompat.frobeniusLift_map_le A ℓ t S⟩

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
