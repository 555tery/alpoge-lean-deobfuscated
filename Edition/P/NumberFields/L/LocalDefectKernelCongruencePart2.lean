/- Reading edition
Shows that the integer cast commutes with subtraction and that the Frobenius lift of S
lies in the kernel of t − t′. Deduces that local defects agree for matrices that coincide
on S.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalDefectCongr

theorem intMatrixCast_sub2 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    intMatrixCast R (t - t') = intMatrixCast R t - intMatrixCast R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem lift_le_ker_sub (placeImage : frobeniusLiftCompat) (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ)) :
    A.B.placeImage ℓ S ≤ SubmoduleModel.Sub.comap2 (t - t') ⊥ := by
  rw [← intMatrixCast_sub2] at h
  have hInfSpec := (placeImage A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hInfSpec
  rw [hInfSpec]
  exact inf_le_right

end LocalDefectCongr

theorem local_defect_congr_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectCongr := by
  intro A ℓ ι κ _ _ t t' S h
  rw [ArithmeticModel2.localMapDefect, ArithmeticModel2.localMapDefect, MatrixAndDegreeTheory.map_eq_of_le_ker_sub h,
    MatrixAndDegreeTheory.map_eq_of_le_ker_sub (LocalDefectCongr.lift_le_ker_sub placeImage A ℓ h)]

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
