/- Reading edition
Uses a determinant estimate and bounds on complex embeddings to control the logarithmic
heights of integral coordinates after clearing a denominator.
-/

module
public import P.Arithmetic.I.IntegralPrimitiveElementHeightInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace PowerBasisCoordinateHeights
open NumberField

theorem norm_det_le_card_pow_mul_bound_pow2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  rw [Matrix.det_apply']
  have hCardPermLe : (Fintype.card (Equiv.Perm n) : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n := by
    have h : Fintype.card (Equiv.Perm n) ≤ Fintype.card (n → n) :=
      Fintype.card_le_of_injective (fun σ : Equiv.Perm n => (σ : n → n)) DFunLike.coe_injective
    rw [Fintype.card_fun] at h
    exact_mod_cast h
  calc ‖∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, c ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c := by
              gcongr with i
              exact hc _ _
          _ = c ^ Fintype.card n := by simp
    _ = (Fintype.card (Equiv.Perm n) : ℝ) * c ^ Fintype.card n := by simp
    _ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n :=
        mul_le_mul_of_nonneg_right hCardPermLe (pow_nonneg hc0 _)

theorem norm_embedding_le_house2 {F : Type} [Field F] [NumberField F] (φ : F →ₐ[ℚ] ℂ) (y : F) : ‖φ y‖ ≤ house y := by
  unfold house
  have := norm_le_pi_norm (canonicalEmbedding F y) (φ : F →+* ℂ)
  simpa using this

theorem coe_eq_algebraMap2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

end PowerBasisCoordinateHeights

open NumberField

theorem power_basis_coordinate_height_bound : powerBasisCoordinateHeightBound := by
  intro F _ _ d θ f Δ hd hfMonic hfd hfIrred hind hθ hΔ hDeltaHeight x v hx a
  have hX1 : 1 ≤ logDiscriminantScale F := one_le_log_discriminant_scale F
  have : Nonempty (Fin d) := ⟨a⟩
  set H : ℝ := max 1 (house (θ : F)) with hH
  set X : ℝ := max 1 (house (x : F)) with hDef8
  have hOneLeH : 1 ≤ H := le_max_left _ _
  have hOneLeX : 1 ≤ X := le_max_left _ _
  have hLinIndep : LinearIndependent ℤ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    have h := hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F))
    convert h using 1
    funext j
    simp
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hLinIndep
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hd])
  have hb : ∀ j, b j = (θ : F) ^ (j : ℕ) := fun j => by simp [b]
  have hcard : Fintype.card (Fin d) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, hd, Fintype.card_fin]
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hM : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  rw [hM, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := by
    refine Algebra.discr_isIntegral ℚ (fun j => ?_)
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [← hn]
    simp
  have hDetNormGe : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnNeZero
    nlinarith [norm_nonneg M.det]
  have hExpand : ∀ i, (Δ : ℂ) * e i (x : F) = ∑ j, M i j * (v j : ℂ) := by
    intro i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hx
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    rw [PowerBasisCoordinateHeights.coe_eq_algebraMap2 x, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [M, mul_comm]
  have hMulVecEq : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    rw [hExpand i]
    rfl
  have hAdjugate : M.det • (fun j => (v j : ℂ)) = M.adjugate.mulVec (fun i => (Δ : ℂ) * e i (x : F)) := by
    rw [← hMulVecEq, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun hAdjugate a
    simpa [Matrix.mulVec, dotProduct] using h
  have hHPos : 0 < H := lt_of_lt_of_le one_pos hOneLeH
  have hXPos : 0 < X := lt_of_lt_of_le one_pos hOneLeX
  have hEntryLe : ∀ i j, ‖M i j‖ ≤ H ^ d := by
    intro i j
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    calc ‖e i (θ : F)‖ ^ (j : ℕ) ≤ H ^ (j : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) ((PowerBasisCoordinateHeights.norm_embedding_le_house2 (e i) _).trans (le_max_right _ _)) _
      _ ≤ H ^ d := pow_le_pow_right₀ hOneLeH (le_of_lt j.isLt)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := by
    intro i
    rw [Matrix.adjugate_apply]
    have hc : ∀ k l, ‖M.updateRow i (Pi.single a 1) k l‖ ≤ H ^ d := by
      intro k l
      by_cases hk : k = i
      · subst hk
        rw [Matrix.updateRow_self]
        have h1 : ‖(Pi.single a (1 : ℂ) : Fin d → ℂ) l‖ ≤ 1 := by
          by_cases hl : l = a
          · subst hl
            simp
          · simp [hl]
        exact h1.trans (one_le_pow₀ hOneLeH)
      · rw [Matrix.updateRow_ne hk]
        exact hEntryLe k l
    have h := PowerBasisCoordinateHeights.norm_det_le_card_pow_mul_bound_pow2 _ (H ^ d) (le_of_lt (pow_pos hHPos _)) hc
    simpa [Fintype.card_fin] using h
  have hw : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ max 1 |(Δ : ℝ)| * X := by
    intro i
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((PowerBasisCoordinateHeights.norm_embedding_le_house2 (e i) _).trans (le_max_right _ _))
      (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hbound : |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
    have h1 : ‖M.det * (v a : ℂ)‖ ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
      rw [hca]
      calc ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖
          ≤ ∑ i, ‖M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hadj i) (hw i) (norm_nonneg _) (le_trans (norm_nonneg _) (hadj i))
        _ = (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [norm_mul, Complex.norm_intCast] at h1
    have h2 : |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hDetNormGe
    linarith
  have hOneLeD : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a.elim0)
    exact_mod_cast this
  have hdPos : (0 : ℝ) < d := lt_of_lt_of_le one_pos hOneLeD
  have hMaxPos : (0 : ℝ) < max 1 |(Δ : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hDPowPos : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hdPos _
  have hHp : (0 : ℝ) < (H ^ d) ^ d := pow_pos (pow_pos hHPos _) _
  have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ d * (H ^ d) ^ d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeD) (one_le_pow₀ (one_le_pow₀ hOneLeH))
  have hmax : max 1 |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) :=
    max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeD hR1)
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hOneLeX)) hbound
  have hL : Real.log (max 1 |(v a : ℝ)|) ≤ Real.log (d : ℝ) + ((d : ℝ) * Real.log d + (d : ℝ) * ((d : ℝ) * Real.log H))
      + (Real.log (max 1 |(Δ : ℝ)|) + Real.log X) := by
    have h := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    rw [Real.log_mul (mul_ne_zero hdPos.ne' (mul_ne_zero hDPowPos.ne' hHp.ne')) (mul_ne_zero hMaxPos.ne' hXPos.ne'),
      Real.log_mul hdPos.ne' (mul_ne_zero hDPowPos.ne' hHp.ne'), Real.log_mul hDPowPos.ne' hHp.ne',
      Real.log_mul hMaxPos.ne' hXPos.ne'] at h
    simp only [Real.log_pow] at h
    exact h
  have hLogLe : Real.log (d : ℝ) ≤ d := by
    have := Real.log_le_sub_one_of_pos hdPos
    linarith
  have hLogNonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hOneLeD
  have hLogH : Real.log H ≤ 2 * ((d : ℝ) + 1) * logDiscriminantScale F := hθ
  have hLogDelta : Real.log (max 1 |(Δ : ℝ)|) ≤ 4 * ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := hDeltaHeight
  have hc : (importedPrimitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by
    unfold importedPrimitiveElementConstant
    push_cast
    ring
  have hdNonneg : (0 : ℝ) ≤ d := le_of_lt hdPos
  have t1 : (d : ℝ) * Real.log d ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hLogLe hdNonneg
  have t2 : (d : ℝ) * ((d : ℝ) * Real.log H) ≤ (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscriminantScale F)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogH hdNonneg) hdNonneg
  have hSumLe : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := by
    have h1 : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have h2 : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have hMulLe : (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscriminantScale F)) ≤ 2 * ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := by
    have h1 : (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) * logDiscriminantScale F := mul_nonneg (by positivity) (by linarith)
    calc (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscriminantScale F)) = ((d : ℝ) * d) * (2 * ((d :
        ℝ) + 1) * logDiscriminantScale F) := by ring
      _ ≤ ((d : ℝ) + 1) ^ 2 * (2 * ((d : ℝ) + 1) * logDiscriminantScale F) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := by ring
  show Real.log (max 1 |(v a : ℝ)|) ≤ Real.log X + (importedPrimitiveElementConstant d : ℝ) * logDiscriminantScale F
  rw [hc]
  have hRhsNonneg : 0 ≤ ((d : ℝ) + 1) ^ 3 * logDiscriminantScale F := mul_nonneg (by positivity) (by linarith)
  linarith

end ArithmeticCore
