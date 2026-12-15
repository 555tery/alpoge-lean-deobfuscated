/- Reading edition
Defines the doubled embedding of subobjects over integers of F into rational subobjects
indexed by pair coordinates and shows its compatibility with maps, reindexing, kernels,
dimension scaling by 2[F:ℚ] and generation.
-/

import P.NumberFields.P.PairSplitIntegerMatrices

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace PairedScalarRestriction

private theorem blockSum_comap_comap {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.comap2 a).blockSum (X'.comap2 a') = SubmoduleModel.Sub.comap2 (Matrix.fromBlocks a 0 0 a') (X.blockSum X') :=
  SubmoduleModel.Sub.ext fun x => by
    simp only [SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add]
    rfl

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F} (hBAdmissible2 : ArithmeticRestrictionOfScalars (ω := ω) B) (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def doubledEmbed (S : B.M.Sub ι) : A.M.Sub (ι × DoubleIntegralBasisIndex F) :=
  ArithmeticModel.commutant_bound_of_pow_sub (splitToPairMatrix ω e ι) (ArithmeticModel.blockSum2 (hBAdmissible2.st.e ι S) (hBAdmissible2.st.e ι S))

omit [Fintype κ] in
private theorem comap_split_bot :
    SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (splitToPairMatrix ω e ι)) (⊥ : A.M.Sub (ι × DoubleIntegralBasisIndex F)) = ⊥ := by
  classical
  exact SubmoduleModel.Sub.comap_bot_of_leftInverse (by rw [← MatrixAndDegreeTheory.intMatrixCast_mul, pairToSplit_mul_splitToPair, MatrixAndDegreeTheory.intMatrixCast_one])

omit [Fintype κ] in
private theorem map_split_eq_comap_inverse (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    SubmoduleModel.Sub.map (intMatrixCast ℚ (splitToPairMatrix ω e ι)) Z =
        SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (pairToSplitMatrix ω e ι)) Z := by
  classical
  exact SubmoduleModel.Sub.map_eq_comap_of_inverse (by rw [← MatrixAndDegreeTheory.intMatrixCast_mul, splitToPair_mul_pairToSplit, MatrixAndDegreeTheory.intMatrixCast_one])
    (by rw [← MatrixAndDegreeTheory.intMatrixCast_mul, pairToSplit_mul_splitToPair, MatrixAndDegreeTheory.intMatrixCast_one]) Z

private theorem blockSum_self_map_diag {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    ArithmeticModel.blockSum2 (ArithmeticModel.commutant_bound_of_pow_sub t X) (ArithmeticModel.commutant_bound_of_pow_sub t X) =
        ArithmeticModel.commutant_bound_of_pow_sub (Matrix.fromBlocks t 0 0 t) (ArithmeticModel.blockSum2 X X) := by
  dsimp only [ArithmeticModel.blockSum2, ArithmeticModel.commutant_bound_of_pow_sub]
  rw [MatrixAndDegreeTheory.intMatrixCast_block_diag, SubmoduleModel.Sub.map_blockSum_fromBlocks]

theorem doubledEmbed_map_integral (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    doubledEmbed hBAdmissible2 e (S.map (toFieldMatrix t) : B.M.Sub κ) =
        ArithmeticModel.commutant_bound_of_pow_sub (pairExpansion2 e t) (doubledEmbed hBAdmissible2 e S) := by
  unfold doubledEmbed
  rw [hBAdmissible2.st.map, IntegralMatrixExpansion.restrict_scalars_integral_matrix ω hBAdmissible2.b_eq, ← MatrixAndDegreeTheory.int_image_mul,
      ← splitToPair_mul_block_expansion,
    MatrixAndDegreeTheory.int_image_mul]
  exact congrArg _ (blockSum_self_map_diag _ _)

theorem doubledEmbed_map_intMatrix (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    doubledEmbed hBAdmissible2 e (S.map (intMatrixCast F t) : B.M.Sub κ) =
        ArithmeticModel.commutant_bound_of_pow_sub (matrixTensorIdentity (DoubleIntegralBasisIndex F) t) (doubledEmbed hBAdmissible2 e S) := by
  have h : (intMatrixCast F t : Matrix κ ι F) = toFieldMatrix (intMatrixCast (𝓞 F) t) := by ext; simp [toFieldMatrix, intMatrixCast]
  rw [h, doubledEmbed_map_integral, pair_expansion_int_cast]

theorem doubledEmbed_map_reindex (f : ι ≃ κ) (S : B.M.Sub ι) :
    doubledEmbed hBAdmissible2 e (S.map (equivMatrix F f) : B.M.Sub κ) =
      ArithmeticModel.perm_matrix (f.prodCongr (Equiv.refl (DoubleIntegralBasisIndex F))) (doubledEmbed hBAdmissible2 e S) := by
  rw [← IntegralMatrixExpansion.intMatrixCast_permMatrix, doubledEmbed_map_intMatrix, IntegralMatrixExpansion.tensor_identity_equivMatrix, ArithmeticModel.commutant_bound_of_pow_sub,
    IntegralMatrixExpansion.intMatrixCast_permMatrix]

theorem doubledEmbed_comap_intMatrix (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    doubledEmbed hBAdmissible2 e (S.comap2 (intMatrixCast F t) : B.M.Sub ι) =
      SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (matrixTensorIdentity (DoubleIntegralBasisIndex F) t)) (doubledEmbed hBAdmissible2 e S) := by
  classical
  have hV := splitToPair_mul_block_expansion ω e (intMatrixCast (𝓞 F) t)
  rw [expansion_int_cast, pair_expansion_int_cast] at hV
  have hN : Matrix.fromBlocks (matrixTensorIdentity (Fin (finrank ℚ F)) t) 0 0 (matrixTensorIdentity (Fin (finrank ℚ F)) t) *
      pairToSplitMatrix ω e ι = pairToSplitMatrix ω e κ * matrixTensorIdentity (DoubleIntegralBasisIndex F) t := by
    calc _ = pairToSplitMatrix ω e κ * (splitToPairMatrix ω e κ * Matrix.fromBlocks
          (matrixTensorIdentity (Fin (finrank ℚ F)) t) 0 0
            (matrixTensorIdentity (Fin (finrank ℚ F)) t)) * pairToSplitMatrix ω e ι := by
          rw [← Matrix.mul_assoc, pairToSplit_mul_splitToPair, Matrix.one_mul]
      _ = pairToSplitMatrix ω e κ * matrixTensorIdentity (DoubleIntegralBasisIndex F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, splitToPair_mul_pairToSplit,
              Matrix.mul_one]
  unfold doubledEmbed
  dsimp only [ArithmeticModel.blockSum2, ArithmeticModel.commutant_bound_of_pow_sub]
  rw [hBAdmissible2.st.comap, IntegralMatrixExpansion.restrict_scalars_int_matrix_cast2, blockSum_comap_comap, ← MatrixAndDegreeTheory.intMatrixCast_block_diag,
      map_split_eq_comap_inverse,
    map_split_eq_comap_inverse, SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.comap_comap2, ← MatrixAndDegreeTheory.intMatrixCast_mul, ← MatrixAndDegreeTheory.intMatrixCast_mul, hN]

theorem doubledEmbed_inf_kernel (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    doubledEmbed hBAdmissible2 e (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : B.M.Sub κ)) =
      ArithmeticModel.nsmul_eq_zero_of_mem_kernel (pairExpansion2 e t) (doubledEmbed hBAdmissible2 e S) := by
  have hX : hBAdmissible2.st.e ι (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : B.M.Sub κ)) =
      ArithmeticModel.nsmul_eq_zero_of_mem_kernel (restrictScalarsMatrix ω t) (hBAdmissible2.st.e ι S) := by
    rw [map_inf, hBAdmissible2.st.comap, map_bot, IntegralMatrixExpansion.restrict_scalars_integral_matrix ω hBAdmissible2.b_eq]
    rfl
  have hDataZ : ArithmeticModel.blockSum2 (ArithmeticModel.nsmul_eq_zero_of_mem_kernel (restrictScalarsMatrix ω t) (hBAdmissible2.st.e ι S))
      (ArithmeticModel.nsmul_eq_zero_of_mem_kernel (restrictScalarsMatrix ω t) (hBAdmissible2.st.e ι S)) =
      ArithmeticModel.nsmul_eq_zero_of_mem_kernel (splitToPairMatrix ω e κ * Matrix.fromBlocks (restrictScalarsMatrix ω t) 0 0 (restrictScalarsMatrix ω t))
        (ArithmeticModel.blockSum2 (hBAdmissible2.st.e ι S) (hBAdmissible2.st.e ι S)) := by
    dsimp only [ArithmeticModel.blockSum2, ArithmeticModel.nsmul_eq_zero_of_mem_kernel]
    rw [MatrixAndDegreeTheory.intMatrixCast_mul, ← SubmoduleModel.Sub.comap_comap2, comap_split_bot,
      MatrixAndDegreeTheory.intMatrixCast_block_diag, MatrixAndDegreeTheory.blockSum_inf_ker_block_diag]
  unfold doubledEmbed
  rw [hX, hDataZ, splitToPair_mul_block_expansion, MatrixAndDegreeTheory.image_kernel_mul]

theorem dim_doubledEmbed (S : B.M.Sub ι) : FiniteRankModel.size2 (doubledEmbed hBAdmissible2 e S) =
    2 * (finrank ℚ F : ℝ) * FiniteRankModel.size2 S := by
  have h := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (splitToPairMatrix ω e ι)) (ArithmeticModel.blockSum2 (hBAdmissible2.st.e ι S) (hBAdmissible2.st.e ι S))
  rw [comap_split_bot, inf_bot_eq, FiniteRankModel.dim_bot, add_zero, FiniteRankModel.dim_sum, hBAdmissible2.st.size2,
    Fintype.card_fin] at h
  rw [doubledEmbed, ArithmeticModel.commutant_bound_of_pow_sub, ← h]
  ring

theorem doubledEmbed_generated {S : B.M.Sub ι} (hS : B.Generated S) : A.Generated (doubledEmbed hBAdmissible2 e S) :=
  ArithmeticModel.generated_map _ (ArithmeticModel.generated_direct_sum (hBAdmissible2.word ι S hS) (hBAdmissible2.word ι S hS))

end PairedScalarRestriction

end ArithmeticCore.NumberFields
