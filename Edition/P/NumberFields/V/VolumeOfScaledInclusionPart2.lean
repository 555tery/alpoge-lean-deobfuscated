/- Reading edition
Computes images and kernels for the right inclusion matrix and its integer multiples.
Combines the scaling and splitting defect axioms with vanishing degrees to show that the
volume of q times the inclusion equals dim · log|q|.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

variable {A : LocalExpansionData} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem arithmeticAction_inclRight (x : ι → A.M.W) :
    act2 A.M.W (intMatrixCast A.F (inclRight κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arithmeticAction_apply, inclRight]

private theorem map_inclRight_eq_blockSum (K : A.M.Sub ι) : K.map (intMatrixCast A.F (inclRight κ ι)) = (⊥ : A.M.Sub κ).blockSum K :=
  SubmoduleModel.Sub.ext2 fun y => by
    simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_inclRight]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_smul2 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
  ext
  simp

private theorem selRight_mul_inclRight [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRight κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRight, Matrix.one_apply]

private theorem inf_ker_smul_inclRight_eq_bot {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (q • inclRight κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SubmoduleModel.Sub.mem_bot2.2 ?_
  have h := SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_comap2.1 hx.2)
  rw [intMatrixCast_smul2, arithmeticAction_smul_apply, arithmeticAction_inclRight] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem tau_smul_inclRight (smul : LocalDefectSmul) (split : LocalDefectSplit) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.tau2 (q • inclRight κ ι) K = FiniteRankModel.size2 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FiniteRankModel.size2 (K.map (intMatrixCast A.F (inclRight κ ι))) = FiniteRankModel.size2 K := by
    rw [map_inclRight_eq_blockSum, FiniteRankModel.dim_sum, FiniteRankModel.dim_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localMapDefect ℓ (q • inclRight κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FiniteRankModel.size2 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K selRight_mul_inclRight, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)), mul_assoc]
  rw [ArithmeticModel2.tau2, funext term, ((hasSum_log_mul_padicValInt q).mul_right (FiniteRankModel.size2 K)).tsum_eq, mul_comm]

theorem volume_smul_of_axioms (smul : LocalDefectSmul) (split : LocalDefectSplit) (zero : DegBotTopZero) : VolumeSmulIncl := by
  intro A ι κ _ _ K q hK hq
  rw [mapDegreeDefect2, inf_ker_smul_inclRight_eq_bot hq, intMatrixCast_smul2, SubmoduleModel.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    tau_smul_inclRight smul split hq, map_inclRight_eq_blockSum, A.dg.blockSum _ _ (SubmoduleModel.Generated.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
