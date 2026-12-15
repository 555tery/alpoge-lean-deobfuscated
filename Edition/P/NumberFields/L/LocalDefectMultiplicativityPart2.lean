/- Reading edition
Shows that casting integer matrices respects products and that images of kernel
intersections factor. Uses lift compatibility to prove the additive cocycle identity for
local map defects under matrix composition.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalDefectMul
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem map_inf_ker_of_stabilizer (A : LocalExpansionData) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F s) ⊥ := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]

end LocalDefectMul

open LocalDefectMul in
theorem local_defect_mul_of_lift (placeImage : frobeniusLiftCompat) : LocalDefectMul := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (placeImage A ℓ t S).2.2.2
  have hK : A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleModel.Sub.comap2 s ⊥ ⊓ (A.B.placeImage ℓ S).map t =
      (A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥).map t := by
    rw [← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.localMapDefect ℓ (s * t) S = A.B.localMapDefect ℓ s (S.map (intMatrixCast A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.placeImage ℓ (S.map (intMatrixCast A.F t))).map s) (((A.B.placeImage ℓ S).map t).map s) := by
    rw [ArithmeticModel2.localMapDefect, castMatrix_mul, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2]
    exact (A.B.pl ℓ).T.rel_add (SubmoduleModel.Sub.map_mono2 s hXY) (placeImage A ℓ s (S.map (intMatrixCast A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_eq_rel_map_add_rel_kernel s hXY
  rw [← (A.B.pl ℓ).T.rel_refl (_ ⊓ _), hK] at h₂
  have h₃ : A.B.localMapDefect ℓ t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleModel.Sub.comap2 s ⊥)
        ((A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 (s * t) ⊥).map t) := by
    rw [ArithmeticModel2.localMapDefect, map_inf_ker_of_stabilizer, (placeImage A ℓ s (S.map (intMatrixCast A.F t))).2.2.1, (placeImage A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
