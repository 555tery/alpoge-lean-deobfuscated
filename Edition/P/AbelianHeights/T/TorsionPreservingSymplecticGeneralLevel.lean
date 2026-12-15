/- Reading edition
Proves the torsion preserving affine map result for theta levels N ≥ 2, assuming general
nonvanishing and the translation formula, yielding a congruent symplectic matrix.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma matrix_ext_of_mulVec_single {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma int_matrix_cast_injective {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma map_int_cast_complex_mul2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma map_int_cast_complex_sub (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma map_int_cast_complex_one : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma fromBlocks_mem_symplectic_and_eq_action (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (hBTau : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (hRTau2 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = siegelAction (fromBlocks T (-Q) (-S) P) τ := by
  set pComplex := P.map (Int.cast : ℤ → ℂ) with hPc
  set qComplex := Q.map (Int.cast : ℤ → ℂ) with hDenPos
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set tComplex := T.map (Int.cast : ℤ → ℂ) with hCountBound
  have hTransposeR : Rᵀ = Scᵀ * τ' + tComplexᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : tComplexᵀ * Sc = Scᵀ * tComplex := by
    rw [hTransposeR, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (pComplex - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at hBTau
    rw [mul_sub, ← Matrix.mul_assoc, hBTau, sub_sub_cancel]
  have h3 : τ' * (pComplex - Sc * τ) = tComplex * τ - qComplex := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq hRTau2.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : tComplexᵀ * pComplex - Scᵀ * qComplex = 1 := by
    calc tComplexᵀ * pComplex - Scᵀ * qComplex = Scᵀ * (tComplex * τ - qComplex) + tComplexᵀ * (pComplex - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc tComplexᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (pComplex - Sc * τ) := by rw [← h3, hTransposeR, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have hPtTSubQtSEqOne : pComplexᵀ * tComplex - qComplexᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (pComplex - Sc * τ)ᵀ * (tComplex * τ - qComplex) = (tComplex * τ - qComplex)ᵀ * (pComplex - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have hSkewProductEq : (pComplex - Sc * τ)ᵀ * (tComplex * τ - qComplex) - (tComplex * τ - qComplex)ᵀ * (pComplex - Sc * τ) =
      (qComplexᵀ * pComplex - pComplexᵀ * qComplex) + (pComplexᵀ * tComplex - qComplexᵀ * Sc - 1) * τ - τ * (tComplexᵀ * pComplex - Scᵀ * qComplex - 1) -
        τ * (Scᵀ * tComplex - tComplexᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, hPtTSubQtSEqOne, h1] at hSkewProductEq
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at hSkewProductEq
  rw [eq_comm, sub_eq_zero] at hSkewProductEq
  have hTtSEqStT : Tᵀ * S = Sᵀ * T := int_matrix_cast_injective (by
    rw [map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map]; exact h1)
  have hTtPSubStQEqOne : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_cast_injective (by
    rw [map_int_cast_complex_sub, map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map, map_int_cast_complex_one]; exact h4)
  have hQtPEqPtQ : Qᵀ * P = Pᵀ * Q := int_matrix_cast_injective (by
    rw [map_int_cast_complex_mul2, map_int_cast_complex_mul2, transpose_map, transpose_map]; exact hSkewProductEq)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, hTtSEqStT]
  · simp [transpose_neg, hQtPEqPtQ]
  · simpa [transpose_neg] using hTtPSubStQEqOne
  · have hXR : (pComplex - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [siegelAction, siegelDenominator, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← hDenPos, ← hCountBound, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma int_vec_cast_add (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma int_vec_cast_smul (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma int_vec_cast_sub (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma int_vec_cast_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma int_vec_cast_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma latticePoint_zero2 (τ : Matrix (Fin g) (Fin g) ℂ) : periodVector2 τ 0 0 = 0 := by
  rw [periodVector2, int_vec_cast_zero, mulVec_zero, add_zero]

private lemma weierstrass_point_add2 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    periodVector2 τ (p + r) (q + s) = periodVector2 τ p q + periodVector2 τ r s := by
  simp only [periodVector2, int_vec_cast_add, mulVec_add]
  abel

private lemma periodVector_sub (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    periodVector2 τ (p - r) (q - s) = periodVector2 τ p q - periodVector2 τ r s := by
  simp only [periodVector2, int_vec_cast_sub, mulVec_sub]
  abel

private lemma latticePoint_smul (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    periodVector2 τ (k • p) (k • q) = (k : ℂ) • periodVector2 τ p q := by
  simp only [periodVector2, int_vec_cast_smul, mulVec_smul, smul_add]

private lemma lattice_image_mod_level_product {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (hTorsionMap : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaledPeriodVector τ M p q + b = scaledPeriodVector τ' M p q + (N : ℂ) • periodVector2 τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ periodVector2 τ p q =
      periodVector2 τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := hTorsionMap 0 0
  have hb : b = (N : ℂ) • periodVector2 τ' p0 q0 := by
    rwa [scaledPeriodVector, scaledPeriodVector, latticePoint_zero2, latticePoint_zero2, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := hTorsionMap p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [scaledPeriodVector, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ periodVector2 τ p q) = (M : ℂ)⁻¹ • periodVector2 τ' p q +
      (N : ℂ) • (periodVector2 τ' p' q' - periodVector2 τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', weierstrass_point_add2, latticePoint_smul, periodVector_sub]
  push_cast
  rfl

private def matrixOfColumns (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma matrixOfColumns_mulVec_single (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixOfColumns v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixOfColumns]

private lemma exists_congruent_blocks_of_torsion {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (hTorsionMap : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaledPeriodVector τ M p q + b = scaledPeriodVector τ' M p q + (N : ℂ) • periodVector2 τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, IsCongruentToIdentity (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose hInput30 pairVector hf using lattice_image_mod_level_product hM τ τ' R b hTorsionMap
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨matrixOfColumns fun j => Pi.single j 1 + k • hInput30 (Pi.single j 1) 0,
    matrixOfColumns fun j => 0 + k • pairVector (Pi.single j 1) 0,
    matrixOfColumns fun j => 0 + k • hInput30 0 (Pi.single j 1),
    matrixOfColumns fun j => Pi.single j 1 + k • pairVector 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixOfColumns, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine matrix_ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, matrixOfColumns_mulVec_single,
      matrixOfColumns_mulVec_single]
    have := hf (Pi.single j 1) 0
    unfold periodVector2 at this
    rw [int_vec_cast_single, int_vec_cast_zero, add_zero] at this
    exact this
  · refine matrix_ext_of_mulVec_single fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, matrixOfColumns_mulVec_single, matrixOfColumns_mulVec_single]
    have := hf 0 (Pi.single j 1)
    unfold periodVector2 at this
    rw [int_vec_cast_single, int_vec_cast_zero, mulVec_zero, zero_add] at this
    exact this

private lemma intCast_mulVec_single (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma theta_lattice_translation_scaled (hq : ThetaTranslationFormula) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : ThetaCharacteristic g N) :
    thetaSeries N τ (z + (N : ℂ) • periodVector2 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * thetaSeries N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [latticePoint_smul, Int.cast_natCast, int_vec_cast_smul, int_vec_cast_smul, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have hScaledPDotShift : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hFractionDotScaledQ : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hScaledPDotShift, hFractionDotScaledQ, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma eq_zero_of_exp_affine_eq_one {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma symmetrized_exponent_mul_period (hq : ThetaTranslationFormula) (hnz : ThetaNonvanishing2) {N : ℕ}
    (hN : 2 ≤ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ')
    (hF : ∀ z, thetaVector N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • thetaVector N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ periodVector2 τ p q = periodVector2 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ periodVector2 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have hNNe : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hNNe
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set pPrimeComplex : Fin g → ℂ := fun j => (p' j : ℂ) with hPLeC1L
  set lam : Fin g → ℂ := (N : ℂ) • periodVector2 τ p q with hLamBound
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pPrimeComplex ⬝ᵥ τ' *ᵥ pPrimeComplex))) - 2 * Real.pi * I * ((N : ℂ) * (pPrimeComplex ⬝ᵥ w))
  have hExpDifferenceEqOne : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have hAffineTranslate : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • periodVector2 τ' p' q' := by
      rw [mulVec_add, hLamBound, mulVec_smul, hl]
      abel
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [hAffineTranslate, theta_lattice_translation_scaled hq hNNe τ' hτ'.1, e2, hLamBound, theta_lattice_translation_scaled hq hNNe τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', hLamBound, hpc, hPLeC1L]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have hDifferenceAlongLine : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (pPrimeComplex ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pPrimeComplex)) = 0 := by
    intro v
    have h := eq_zero_of_exp_affine_eq_one fun t => by rw [← hDifferenceAlongLine v t]; exact hExpDifferenceEqOne (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (pPrimeComplex ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have hLinearCoeffEq : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ pPrimeComplex) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [hLamBound, mulVec_smul] at hLinearCoeffEq
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun hLinearCoeffEq j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ periodVector2 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ pPrimeComplex) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem torsion_preserving_symplectic_general_level : assemblyOfThetaAffineRule := by
  intro hq hnz hfac g N M τ τ' R b hN hM _ hτ hτ' hF2 hTorsionMap
  obtain ⟨A, l, c0, hF⟩ := hfac g N τ τ' R b hN hτ hτ' hF2
  obtain ⟨P, Q, S, T, hcong, hRTau2, hR⟩ := exists_congruent_blocks_of_torsion hM τ τ' R b hTorsionMap
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with hBDef
  have hBSymm : B.IsSymm := by
    rw [IsSymm, hBDef, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hFactor := symmetrized_exponent_mul_period hq hnz hN hτ hτ' hF
  have hBasisImageTau : ∀ j, periodVector2 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [periodVector2, int_vec_cast_single, int_vec_cast_zero, add_zero]
  have hBasisImageId : ∀ j, periodVector2 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [periodVector2, int_vec_cast_single, int_vec_cast_zero, mulVec_zero, zero_add]
  have hBTau : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_ext_of_mulVec_single fun j => ?_
    have h := hFactor (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [hBasisImageTau, mulVec_mulVec, hRTau2, add_mulVec, ← mulVec_mulVec, intCast_mulVec_single,
        intCast_mulVec_single]
      rfl)
    rw [hBasisImageTau, mulVec_mulVec, int_vec_cast_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, intCast_mulVec_single]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_ext_of_mulVec_single fun j => ?_
    have h := hFactor 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [hBasisImageId, hR, add_mulVec, ← mulVec_mulVec, intCast_mulVec_single, intCast_mulVec_single]
      rfl)
    rw [hBasisImageId, int_vec_cast_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, intCast_mulVec_single]
  obtain ⟨hActionAux, hact⟩ :=
    fromBlocks_mem_symplectic_and_eq_action τ τ' R B P Q S T hτ.1 hτ'.1 hBSymm hBS hBTau hRTau2 hR
  exact ⟨_, hActionAux, hcong, hact⟩

end ArithmeticCore.AbelianHeights2
