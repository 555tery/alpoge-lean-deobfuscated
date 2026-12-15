/- Reading edition
Computes the relative height between an image and its scaled tensor power as ϑ times
dimension. Deduces that multiplying a matrix by a nonzero integer q adds the q-adic
valuation times the image dimension to the local defect.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates SubmoduleModel SubmoduleModel.Sub

namespace LocalDefectSmul
variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_map_lift_shift (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hKernelEq : A.B.placeImage ℓ (S ⊓ comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.placeImage ℓ S ⊓ comap2 t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.bracket2 ℓ).T.rel ((A.B.placeImage ℓ S).map t) ((A.bracket2 ℓ).T.scale2 ϑ ((A.B.placeImage ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteRankModel.size2 (S.map (intMatrixCast A.F t))) := by
  have e := SubmoduleGrowthTheory.rel_map_shift_add_kernel_growth t (A.B.pure2 ℓ S).1 (hKernelEq ▸ (A.B.pure2 ℓ _).1) h
  rw [← hKernelEq, (A.B.pure2 ℓ S).2, (A.B.pure2 ℓ _).2, FiniteRankModel.dim_eq_map_add_ker (intMatrixCast A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteRankModel.dim_nonneg _)) (mul_nonneg h (FiniteRankModel.dim_nonneg _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end LocalDefectSmul

theorem local_defect_smul_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectSmul := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
    ext
    simp [intMatrixCast]
  have hC := (A.bracket2 ℓ).T.mapMem t _ (A.B.pure2 ℓ S).1.1
  have e' : (A.B.placeImage ℓ S).map (q • t) = (A.bracket2 ℓ).T.scale2 (padicValInt ℓ q) ((A.B.placeImage ℓ S).map t) := by
    rw [← A.B.shiftOverlap ℓ _ hC q hq, Sub.map_map2, Matrix.smul_mul, Matrix.one_mul]
  rw [ArithmeticModel2.localMapDefect, e, map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    (A.bracket2 ℓ).T.rel_add (map_smul_matrix_le q t _) (placeImage A ℓ t S).2.2.2, e',
    LocalDefectSmul.rel_map_lift_shift A ℓ t S (placeImage A ℓ t S).2.2.1 (Nat.cast_nonneg _), ArithmeticModel2.localMapDefect]

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
