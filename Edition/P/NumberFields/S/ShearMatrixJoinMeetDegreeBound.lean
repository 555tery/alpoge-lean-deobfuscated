/- Reading edition
Uses an invertible shear to realize joins and meets by projection and preimage, then
bounds the index weight discrepancy including the join defect by four.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates Matrix

private theorem int_matrix_cast_mul3 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem int_matrix_cast_one2 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem univariateOver_intMatrixCast {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    toFieldMatrix (intMatrixCast (𝓞 F) t) = intMatrixCast F t := by
  ext k i
  simp [toFieldMatrix, intMatrixCast]

variable {A₀ : ArithmeticModel} {F : Type} [Field F] [NumberField F]

private theorem tau_nonneg (B : ArithmeticModel2 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.tau2 t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem map_lift_le_lift_map (B : ArithmeticModel2 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.placeImage ℓ S).map t ≤ B.placeImage ℓ (S.map (intMatrixCast F t)) :=
  calc (B.placeImage ℓ S).map t = B.op ℓ (intMatrixCast (𝓞 F) t) (B.placeImage ℓ S) := (B.op_intMatrix ℓ t _).symm
    _ ≤ B.placeImage ℓ (S.map (toFieldMatrix (intMatrixCast (𝓞 F) t))) := B.op_sub ℓ _ S
    _ = B.placeImage ℓ (S.map (intMatrixCast F t)) := by rw [univariateOver_intMatrixCast]

private theorem frobeniusLift_map_le_map_of_inverse (B : ArithmeticModel2 A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.placeImage ℓ (S.map (intMatrixCast F u)) ≤ (B.placeImage ℓ S).map u := by
  have h := map_lift_le_lift_map B ℓ v (S.map (intMatrixCast F u))
  rw [SubmoduleModel.Sub.map_map2, ← int_matrix_cast_mul3, hvu, int_matrix_cast_one2, SubmoduleModel.Sub.map_one2] at h
  calc B.placeImage ℓ (S.map (intMatrixCast F u)) = ((B.placeImage ℓ (S.map (intMatrixCast F u))).map v).map u := by
        rw [SubmoduleModel.Sub.map_map2, huv, SubmoduleModel.Sub.map_one2]
    _ ≤ (B.placeImage ℓ S).map u := SubmoduleModel.Sub.map_mono2 u h

private def shearMatrix : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def inverseShearMatrix2 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem inverse_shear_mul_shear : inverseShearMatrix2 * shearMatrix = 1 := by
  simp [shearMatrix, inverseShearMatrix2, fromBlocks_multiply]

private theorem shear_mul_inverse_shear : shearMatrix * inverseShearMatrix2 = 1 := by
  simp [shearMatrix, inverseShearMatrix2, fromBlocks_multiply]

private theorem projLeft_mul_shear_eq_fromCols : projLeft Unit Unit * shearMatrix = fromCols 1 1 := by
  ext k (i | i) <;> simp [shearMatrix, mul_apply, projLeft]

private theorem cast_shear_matrix (R : Type) [CommRing R] : intMatrixCast R shearMatrix = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [shearMatrix, intMatrixCast]

private theorem intMatrixCast_fromCols_one_one (R : Type) [CommRing R] :
    intMatrixCast R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [intMatrixCast]

private theorem action_inclRight_eq_zero_left {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    act2 W (intMatrixCast R (inclRight Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [arithmeticAction_apply, inclRight, intMatrixCast]

private theorem map_projLeft_shear_eq_sup (B : ArithmeticModel2 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.blockSum S').map (intMatrixCast F shearMatrix)).map (intMatrixCast F (projLeft Unit Unit)) = S ⊔ S' := by
  rw [SubmoduleModel.Sub.map_map2, ← int_matrix_cast_mul3, projLeft_mul_shear_eq_fromCols, intMatrixCast_fromCols_one_one, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_one2,
    SubmoduleModel.Sub.map_one2]

private theorem comap_inclRight_shear_eq_inf (B : ArithmeticModel2 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.blockSum S').map (intMatrixCast F shearMatrix)).comap2 (intMatrixCast F (inclRight Unit Unit)) = S ⊓ S' :=
        SubmoduleModel.Sub.ext2 fun y => by
  simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_prod2, action_inclRight_eq_zero_left,
      cast_shear_matrix,
    arithmeticAction_fromBlocks, arithmeticAction_one_apply, arithmeticAction_zero_apply, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem local_join_defect_le_proj_defect (B : ArithmeticModel2 A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.localMapDefect ℓ (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix)) ≠ ∞) :
    B.localJoinDefect ℓ S S' ≤ (B.localMapDefect ℓ (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix))).toReal := by
  have hle : (B.placeImage ℓ ((S.blockSum S').map (intMatrixCast F shearMatrix))).map (projLeft Unit Unit) ≤
      B.placeImage ℓ S ⊔ B.placeImage ℓ S' :=
    calc (B.placeImage ℓ ((S.blockSum S').map (intMatrixCast F shearMatrix))).map (projLeft Unit Unit)
        ≤ ((B.placeImage ℓ (S.blockSum S')).map shearMatrix).map (projLeft Unit Unit) :=
          SubmoduleModel.Sub.map_mono2 _ (frobeniusLift_map_le_map_of_inverse B ℓ inverse_shear_mul_shear shear_mul_inverse_shear _)
      _ = B.placeImage ℓ S ⊔ B.placeImage ℓ S' := by
          rw [SubmoduleModel.Sub.map_map2, projLeft_mul_shear_eq_fromCols, B.blockSum3, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2,
              SubmoduleModel.Sub.map_one2]
  unfold ArithmeticModel2.localMapDefect at h ⊢
  rw [map_projLeft_shear_eq_sup] at h ⊢
  exact ENNReal.toReal_mono h (MeasuredSystem.rel_anti_right _ _ hle)

private theorem joinDefect_le_tau_projLeft_shear (B : ArithmeticModel2 A₀ F) (S S' : B.M.Sub Unit)
    (h : B.globalMapDefect (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix)) ≠ ∞) :
    B.joinDefect S S' ≤ B.tau2 (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix)) := by
  have fin : ∀ ℓ : Nat.Primes, B.localMapDefect ℓ (projLeft Unit Unit)
      ((S.blockSum S').map (intMatrixCast F shearMatrix)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.localMapDefect ℓ (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.localJoinDefect ℓ S S' ≤
      Real.log ℓ * (B.localMapDefect ℓ (projLeft Unit Unit) ((S.blockSum S').map (intMatrixCast F shearMatrix))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (local_join_defect_le_proj_defect B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have hLogTermNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.localJoinDefect ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le hLogTermNonneg hle) hsum

private theorem shear_matrix_height_le_one : matrixHeight shearMatrix ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [shearMatrix]

private theorem shear_log_row_support_le : logRowSupport shearMatrix ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : shearMatrix = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := MatrixAndDegreeTheory.rowLogCost_le_sizeLogCost (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := MatrixAndDegreeTheory.rowLogCost_le_sizeLogCost (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, MatrixAndDegreeTheory.row_log_cost_from_rows]
  exact_mod_cast add_le_add h₁ h₂

theorem index_weight_join_meet_lower_bound : IndexWeightJoinMeetBound := by
  intro A S S' hS hS'
  have hX : A.B.Generated (S.blockSum S') := SubmoduleModel.Generated.blockSum hS hS'
  have hGenerated : A.B.Generated ((S.blockSum S').map (intMatrixCast A.F shearMatrix)) := SubmoduleModel.Generated.map _ hX
  have inj : Function.Injective shearMatrix.mulVec := fun x y e => by
    have := congrArg inverseShearMatrix2.mulVec e
    simpa [mulVec_mulVec, inverse_shear_mul_shear] using this
  have hShear := A.dg.commutant_bound_of_pow_sub shearMatrix _ hX inj
  have hCut := A.dg.cut _ hGenerated
  rw [map_projLeft_shear_eq_sup, comap_inclRight_shear_eq_inf] at hCut
  rw [A.dg.blockSum _ _ hS hS'] at hShear
  have hBlockSum := tau_nonneg A.B shearMatrix (S.blockSum S')
  have hJoinDefect := joinDefect_le_tau_projLeft_shear A.B S S' (A.dg.summable (projLeft Unit Unit) _ hGenerated)
  have hnorm : Real.log (matrixHeight shearMatrix) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast shear_matrix_height_le_one)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FiniteRankModel.dim_nonneg (S.blockSum S')) hnorm
  have hrows := shear_log_row_support_le
  have hLogThreeLeTwiceLogTwo : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hLogTwo : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have hLogTwoLt := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hCut
  simp only [LocalExpansionData.indexWeight]
  push_cast at hCut
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
