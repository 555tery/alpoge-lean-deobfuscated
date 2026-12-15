/- Reading edition
Proves that symplectic changes of period preserve theta functions of each level through an
affine substitution and exponential factor, using lattice identities and parity.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem intCastVec_mulVec (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    intVecToComplex2 (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ intVecToComplex2 v := by
  ext i
  simp [intVecToComplex2, mulVec, dotProduct]

private theorem intCastVec_add (u v : Fin g → ℤ) :
    intVecToComplex2 (u + v) = intVecToComplex2 u + intVecToComplex2 v := by
  ext i
  simp [intVecToComplex2]

private theorem intCastVec_sub (u v : Fin g → ℤ) :
    intVecToComplex2 (u - v) = intVecToComplex2 u - intVecToComplex2 v := by
  ext i
  simp [intVecToComplex2]

private theorem intCastVec_neg (u : Fin g → ℤ) : intVecToComplex2 (-u) = -intVecToComplex2 u := by
  ext i
  simp [intVecToComplex2]

private theorem intCastVec_dotProduct (u v : Fin g → ℤ) :
    intVecToComplex2 u ⬝ᵥ intVecToComplex2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [intVecToComplex2, dotProduct]

private theorem map_mul_intCast2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem int_matrix_cast_congr {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem dotProduct_mulVec_mulVec {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem symplectic_block_identities {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem symplectic_cross_difference {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem re_complexified_quadratic_form (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem complexified_posDef_form_ne_zero {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (hWitness : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have hRe := re_complexified_quadratic_form Y v
  rw [h, Complex.zero_re] at hRe
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply hWitness
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem sub_conjTranspose_eq_two_I_smul_im {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem conjTranspose_intCast_eq_transpose (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem det_symplecticDenominator_ne_zero {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    (symplecticDenominator γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := symplectic_block_identities hγ
  intro h
  obtain ⟨v, hWitness, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hATC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, map_mul_intCast2, transpose_map] using int_matrix_cast_congr hAC
  have hBTD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, map_mul_intCast2, transpose_map] using int_matrix_cast_congr hBD
  have hATD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, map_mul_intCast2, transpose_map, Matrix.map_sub] using int_matrix_cast_congr hAD
  have hQ : symplecticDenominator γ τ = C * τ + D := rfl
  have hCTauH : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_intCast_eq_transpose, conjTranspose_intCast_eq_transpose]
  have hATauH : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_intCast_eq_transpose, conjTranspose_intCast_eq_transpose]
  have key := symplectic_cross_difference hATC hBTD hATD τᴴ τ
  rw [← hCTauH, ← hATauH] at key
  rw [hQ] at hMulVecZero
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecZero, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hMulVecZero, star_zero, zero_dotProduct]
  rw [sub_conjTranspose_eq_two_I_smul_im hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have hTwoINe : (2 * I : ℂ) ≠ 0 := by simp
  exact complexified_posDef_form_ne_zero hτ.2 hWitness ((mul_eq_zero.mp h0).resolve_left hTwoINe)

private def thetaTranslationExponent (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def IsThetaQuasiperiodic (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂)) =
      exp (thetaTranslationExponent a τ (intVecToComplex2 m₂) z) * f z

private theorem isThetaFunctionOfLevel_iff (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : isThetaFunctionOfLevel a τ f ↔ Differentiable ℂ f ∧ IsThetaQuasiperiodic a τ f := by
  have h0 : intVecToComplex2 (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [intVecToComplex2]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂) = z + τ *ᵥ intVecToComplex2 m₂ + intVecToComplex2 m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, thetaTranslationExponent] using hf m 0 z
  · simpa [h0, thetaTranslationExponent] using hf 0 m z

private theorem theta_quasiperiodic_pullback_iff {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂) =
      intVecToComplex2 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ intVecToComplex2 (-(C *ᵥ m₁) + D *ᵥ m₂))
    (hExpPeriod : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂))) *
          exp (thetaTranslationExponent a τ' (intVecToComplex2 (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (thetaTranslationExponent a τ (intVecToComplex2 m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    IsThetaQuasiperiodic a τ' f ↔ IsThetaQuasiperiodic a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂)) + ε = M *ᵥ z + ε +
        (intVecToComplex2 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ intVecToComplex2 (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, hExpPeriod, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← hExpPeriod, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem dotProduct_mulVec_transpose {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem symmetric_quad_sub_diag_even {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have hXDecomp : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [dotProduct_mulVec_transpose, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [hXDecomp]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have hEvenMul : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using hEvenMul
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem symplectic_lattice_correction_even {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := symmetric_quad_sub_diag_even (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := symmetric_quad_sub_diag_even (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [dotProduct_mulVec_transpose, transpose_mul, transpose_transpose]
  have hDotExpand : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, dotProduct_mulVec_mulVec]
  linear_combination -hk₁ + hDotExpand + hswap - hk₂

private def thetaTransformExponent (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem theta_transform_exponent_shift {τ τ' S matQ : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (hSEq7 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - matQ *ᵥ n₂)
    (hTransEq2 : matQᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * thetaTransformExponent S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        thetaTranslationExponent a τ' n₂ (matQᵀ *ᵥ (z + e)) =
      thetaTranslationExponent a τ m₂ z + a * thetaTransformExponent S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with hLamPos11
  set u := z + e with hu
  set M := matQᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ matQ *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have hSSymm : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec_transpose, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have hDotComm : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := hSSymm _ _
  have hUDot : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [hSEq7, dotProduct_sub, hQi]
  have hLamDot : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [hSEq7, dotProduct_sub, hQi, hTransEq2]
  have hLamMTwo : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [hLamPos11, add_dotProduct]
  have hAddDot : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have hTauNTwoComm : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have hTauMTwoComm : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have hDotCommMu : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have hDOneDot : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [hLamPos11, dotProduct_add, dotProduct_add]
    ring
  have hUMTwo : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have hDotCommZ : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have hEMTwo : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have hTauDOne : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose, hτ]
  unfold thetaTransformExponent thetaTranslationExponent
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * hDotComm + (-2 * c) * hUDot + (-c) * hLamDot + (-c) * hLamMTwo + c * hAddDot +
    c * hTauNTwoComm + (-c) * hTauMTwoComm + (2 * c) * hDotCommMu + c * hDOneDot + (-2 * c) * hUMTwo + (2 * c) * hDotCommZ +
    (-2 * c) * hEMTwo + (-c) * hTauDOne

theorem theta_level_transformation3 : thetaLevelTransformation := by
  intro g γ hγ τ hτ
  obtain ⟨⟨hGammaA, hGammaB, hGammaC⟩, ⟨hAB₀, hABMid, hABLast⟩⟩ := symplectic_block_identities hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with hDAux
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, map_mul_intCast2, transpose_map] using int_matrix_cast_congr hGammaA
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, map_mul_intCast2, transpose_map] using int_matrix_cast_congr hGammaB
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, map_mul_intCast2, transpose_map, Matrix.map_sub] using int_matrix_cast_congr hGammaC
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, map_mul_intCast2, transpose_map] using int_matrix_cast_congr hABMid
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have hTauSymm : τᵀ = τ := hτ.1
  set Q := symplecticDenominator γ τ with hQ
  have hQEq : Q = C * τ + D := rfl
  have hQTrans : Qᵀ = τ * Cᵀ + Dᵀ := by rw [hQEq, transpose_add, transpose_mul, hTauSymm]
  have hNumTrans : (symplecticNumerator γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show symplecticNumerator γ τ = A * τ + B from rfl, transpose_add, transpose_mul, hTauSymm]
  have hQDetUnit : IsUnit Q.det := isUnit_iff_ne_zero.mpr (det_symplecticDenominator_ne_zero hγ hτ)
  have hQInvMul : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hQDetUnit
  have hQMulInv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hQDetUnit
  set M := (Q⁻¹)ᵀ with hM
  have hMQT : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, hQMulInv, transpose_one]
  have hQTM : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, hQInvMul, transpose_one]
  set S := Q⁻¹ * C with hS
  have hCQT : C * Qᵀ = Q * Cᵀ := by
    rw [hQTrans, hQEq, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have hSSymm : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, hQInvMul, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← hCQT]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, hQTM, Matrix.mul_one]
  have hsym : Qᵀ * symplecticNumerator γ τ = (symplecticNumerator γ τ)ᵀ * Q := by
    have h := symplectic_cross_difference hAC hBD hAD τ τ
    rw [sub_self, ← hQTrans, ← hNumTrans, sub_eq_zero] at h
    exact h
  have hQTransposeMul : Qᵀ * symplecticAction2 γ τ = (symplecticNumerator γ τ)ᵀ := by
    rw [show symplecticAction2 γ τ = symplecticNumerator γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, hQMulInv, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (symplecticNumerator γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← hQTrans, ← hNumTrans] at e
    exact sub_eq_zero.mp e
  have hI₂ : (symplecticNumerator γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← hQTrans, ← hNumTrans] at e
    exact sub_eq_zero.mp e
  have hMAction : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂) =
      intVecToComplex2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        symplecticAction2 γ τ *ᵥ intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (intVecToComplex2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        symplecticAction2 γ τ *ᵥ intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂ := by
      rw [mulVec_add, mulVec_mulVec, hQTransposeMul, intCastVec_sub, intCastVec_add, intCastVec_neg,
        intCastVec_mulVec, intCastVec_mulVec, intCastVec_mulVec, intCastVec_mulVec]
      calc _ = ((Qᵀ * A) *ᵥ intVecToComplex2 m₁ - ((symplecticNumerator γ τ)ᵀ * C) *ᵥ intVecToComplex2 m₁) +
            (((symplecticNumerator γ τ)ᵀ * D) *ᵥ intVecToComplex2 m₂ - (Qᵀ * B) *ᵥ intVecToComplex2 m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, hMQT, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have hDATrans : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose hABLast
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [hABLast, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [hABMid, sub_self, zero_mulVec, hDATrans, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ intVecToComplex2 d₁ + intVecToComplex2 d₂) with he
  set q := thetaTransformExponent S e (intVecToComplex2 d₁) with hq
  have hExpPeriod : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂))) *
          exp (thetaTranslationExponent a (symplecticAction2 γ τ)
            (intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (thetaTranslationExponent a τ (intVecToComplex2 m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have hCAction : C *ᵥ (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂) =
        Q *ᵥ intVecToComplex2 m₂ - intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [intCastVec_add, intCastVec_neg, intCastVec_mulVec, intCastVec_mulVec, hQEq]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have hSEq7 : S *ᵥ (intVecToComplex2 m₁ + τ *ᵥ intVecToComplex2 m₂) =
        intVecToComplex2 m₂ - Q⁻¹ *ᵥ intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, hCAction, mulVec_sub, mulVec_mulVec, hQInvMul, one_mulVec]
    have hTheta := theta_transform_exponent_shift a z hTauSymm hSSymm hSEq7 (hMAction m₁ m₂) he
    obtain ⟨k, hk⟩ := symplectic_lattice_correction_even hGammaA hGammaB hGammaC m₁ m₂
    have hDotEq : intVecToComplex2 d₁ ⬝ᵥ intVecToComplex2 m₁ - intVecToComplex2 d₂ ⬝ᵥ intVecToComplex2 m₂ -
        intVecToComplex2 m₁ ⬝ᵥ intVecToComplex2 m₂ + intVecToComplex2 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          intVecToComplex2 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [intCastVec_dotProduct]
      exact_mod_cast hk
    rw [hDotEq, mulVec_add] at hTheta
    rw [← Complex.exp_add, ← Complex.exp_add, hTheta, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, hMQT, one_mulVec]⟩
  have hQDiff : Differentiable ℂ q := by
    rw [hq]
    unfold thetaTransformExponent
    simp only [dotProduct, mulVec]
    fun_prop
  have hMulVecDiff : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q hQDetUnit
  rw [isThetaFunctionOfLevel_iff, isThetaFunctionOfLevel_iff,
    theta_quasiperiodic_pullback_iff A₀ B₀ C₀ D₀ hMAction (hExpPeriod a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((hQDiff.const_mul (a : ℂ)).cexp).mul (hf.comp ((hMulVecDiff M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, hMQT, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (hMulVecDiff _).sub_const _
    exact ((hQDiff.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end ArithmeticCore.AbelianHeights2
