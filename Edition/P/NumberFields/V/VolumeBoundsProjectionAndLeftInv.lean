/- Reading edition
Shows that integer matrices with a scalar left inverse act injectively and invert over a
field. Bounds volume by dim · log q plus row support, and bounds the left projection's
volume by card · log 2.
-/

import P.NumberFields.V.VolumeAxiomReductionsCombined

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates Matrix

namespace VolumeBoundOfLeftInv

theorem mulVec_injective_of_left_inv {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem scaled_left_inv_cast {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • intMatrixCast F s) * intMatrixCast F g = 1 := by
  have hmul : intMatrixCast F s * intMatrixCast F g = (c : F) • 1 := by
    calc intMatrixCast F s * intMatrixCast F g = intMatrixCast F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end VolumeBoundOfLeftInv

theorem volume_bound_of_left_inv (zero : DegBotTopZero) : VolumeBoundOfLeftInv := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have hDegreeBound := A.dg.commutant_bound_of_pow_sub g S hS (VolumeBoundOfLeftInv.mulVec_injective_of_left_inv hc hs)
  have hScaledLogBound := mul_le_mul_of_nonneg_left (MatrixAndDegreeTheory.log_entry_size_le_log_bound hq) (FiniteRankModel.dim_nonneg S)
  rw [mapDegreeDefect3, SubmoduleModel.Sub.comap_bot_of_leftInverse (VolumeBoundOfLeftInv.scaled_left_inv_cast hc hs),
      inf_bot_eq, (zero A).1]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace VolumeProjBound

theorem action_projLeft {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : act2 W (intMatrixCast R (projLeft ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticAction_apply, intMatrixCast, projLeft]

theorem action_inclRight {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : act2 W (intMatrixCast R (inclRight ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arithmeticAction_apply, intMatrixCast, inclRight]

theorem inf_ker_projLeft_eq (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (projLeft ι κ)) (⊥ : A.M.Sub ι) =
      SubmoduleModel.Sub.blockSum (⊥ : A.M.Sub ι) (X.comap2 (intMatrixCast A.F (inclRight ι κ))) := by
  ext x
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_prod2,
      SubmoduleModel.Sub.val_bot2,
    Submodule.mem_bot, action_projLeft, action_inclRight]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end VolumeProjBound

open VolumeProjBound in
theorem volume_proj_bound : ∀ (_ : DegBotTopZero), VolumeProjBound := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hKer := A.dg.blockSum (⊥ : A.M.Sub ι) (X.comap2 (intMatrixCast A.F (inclRight ι κ))) (SubmoduleModel.Generated.bot ι)
      (SubmoduleModel.Generated.comap _ hX)
  rw [(zero A).1] at hKer
  rw [mapDegreeDefect3, inf_ker_projLeft_eq, hKer]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

variable {A : LocalExpansionData} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem arithmeticAction_inclRight (x : ι → A.M.W) :
    act2 A.M.W (intMatrixCast A.F (inclRight κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arithmeticAction_apply, inclRight]

private theorem map_inclRight_eq_blockSum (K : A.M.Sub ι) : K.map (intMatrixCast A.F (inclRight κ ι)) =
    (⊥ : A.M.Sub κ).blockSum K :=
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
private theorem intMatrixCast_smul2 (q : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (q • t) =
    (q : A.F) • intMatrixCast A.F t := by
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

private theorem tau_smul_inclRight (smul : LocalDefectSmul) (split : LocalDefectSplit) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.tau2 (q • inclRight κ ι) K = FiniteRankModel.size2 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FiniteRankModel.size2 (K.map (intMatrixCast A.F (inclRight κ ι))) = FiniteRankModel.size2 K := by
    rw [map_inclRight_eq_blockSum, FiniteRankModel.dim_sum, FiniteRankModel.dim_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localMapDefect ℓ (q • inclRight κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FiniteRankModel.size2 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K selRight_mul_inclRight, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _)), mul_assoc]
  rw [ArithmeticModel2.tau2, funext term, ((hasSum_log_mul_padicValInt q).mul_right (FiniteRankModel.size2 K)).tsum_eq,
      mul_comm]

theorem volume_smul_of_axioms (smul : LocalDefectSmul) (split : LocalDefectSplit) (zero : DegBotTopZero) : VolumeSmulIncl := by
  intro A ι κ _ _ K q hK hq
  rw [mapDegreeDefect3, inf_ker_smul_inclRight_eq_bot hq, intMatrixCast_smul2,
      SubmoduleModel.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    tau_smul_inclRight smul split hq, map_inclRight_eq_blockSum, A.dg.blockSum _ _ (SubmoduleModel.Generated.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

end

end
