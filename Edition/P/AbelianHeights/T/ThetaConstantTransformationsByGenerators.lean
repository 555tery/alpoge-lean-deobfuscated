/- Reading edition
Combines inversion, translation, and integral basis change formulas to derive the
symplectic transformation law for theta constants at positive even levels, including
permutations and unit phases.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g M : ℕ}

private def HasThetaConstantTransformation (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)

private lemma mul_to_blocks_bottom_left2 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_to_blocks_bottom_right2 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_map_int_cast_mul2 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma matrix_map_int_cast_add {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma symplectic_denominator_mul (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (symplecticDenominator γ₂ τ).det) :
    symplecticDenominator (γ₁ * γ₂) τ =
      symplecticDenominator γ₁ (symplecticAction2 γ₂ τ) * symplecticDenominator γ₂ τ := by
  have hinv : (symplecticDenominator γ₂ τ)⁻¹ * symplecticDenominator γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show symplecticDenominator γ₁ (symplecticAction2 γ₂ τ) * symplecticDenominator γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (symplecticNumerator γ₂ τ * (symplecticDenominator γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * symplecticDenominator γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [symplecticDenominator, symplecticNumerator, mul_to_blocks_bottom_left2, mul_to_blocks_bottom_right2,
    matrix_map_int_cast_add, matrix_map_int_cast_mul2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma symplectic_denominator_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticDenominator (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have hOneBottomRight : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [symplecticDenominator, h21, hOneBottomRight]

private lemma symplectic_action_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have hOneTopLeft : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [symplecticAction2, symplectic_denominator_one, symplecticNumerator, hOneTopLeft, h12]

private lemma norm_exp_eq_one_of_re_eq_zero {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma exists_unit_norm_square_root (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def reduceCharacteristic (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma reduce_characteristic_cast_eq (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((reduceCharacteristic M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [reduceCharacteristic]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma div_level_eq_reduced_add_quotient (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((reduceCharacteristic M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (reduce_characteristic_cast_eq hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma dvd_sub_of_reduce_characteristic_eq (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : reduceCharacteristic M hM u = reduceCharacteristic M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [reduce_characteristic_cast_eq] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma fin_fun_eq_of_dvd_sub {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have hModEq := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at hModEq
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at hModEq
  exact_mod_cast hModEq.symm

private lemma norm_exp_two_pi_I_mul_real (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  norm_exp_eq_one_of_re_eq_zero (by simp)

private lemma theta_eq_phase_mul_reduced_constant (hS : thetaCharacteristicShifts) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      thetaRealCharacteristic τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * thetaConstant M τ (reduceCharacteristic M hM u, reduceCharacteristic M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((reduceCharacteristic M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), norm_exp_two_pi_I_mul_real _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((reduceCharacteristic M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((reduceCharacteristic M hM u j : ℕ) : ℝ) / M)
    (fun j => ((reduceCharacteristic M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, div_level_eq_reduced_add_quotient hM u, h1, div_level_eq_reduced_add_quotient hM v, h2]

private lemma theta_transform_of_injective_lifts (hS : thetaCharacteristicShifts) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : ThetaCharacteristic g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (rootFactor : ThetaCharacteristic g M → ℂ) (hRootPow4 : ∀ c, ‖rootFactor c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧ ∀ c,
        thetaConstant M (symplecticAction2 γ τ) c =
          h * rootFactor c * thetaRealCharacteristic τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    HasThetaConstantTransformation M γ := by
  choose ζ₁ hζ₁ hClosedReduced using fun c => theta_eq_phase_mul_reduced_constant hS hM (u c) (v c)
  have hPairInj : Function.Injective
      fun c => (reduceCharacteristic M hM (u c), reduceCharacteristic M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (dvd_sub_of_reduce_characteristic_eq hM hcc.1) (dvd_sub_of_reduce_characteristic_eq hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hPairInj), fun c => rootFactor c * ζ₁ c,
    fun c => by rw [norm_mul, hRootPow4, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, hClosedReduced, Equiv.ofBijective_apply]
  ring

private lemma theta_constant_transform_mul (hReduction40 : symplecticActionWellDefined2)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : HasThetaConstantTransformation M γ₁)
    (P₂ : HasThetaConstantTransformation M γ₂) : HasThetaConstantTransformation M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, hP2Eq⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨hS1, hS₂, hcomp⟩ := hReduction40 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := hP2Eq τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, symplectic_denominator_mul _ _ _ hS1]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma theta_constant_transform_right_inv (hReduction40 : symplecticActionWellDefined2)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : HasThetaConstantTransformation M γ) :
    HasThetaConstantTransformation M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := hReduction40 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have hInvAct : symplecticAction2 γ (symplecticAction2 γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, symplectic_action_one]
  have hden := congrArg Matrix.det (symplectic_denominator_mul γ γ' τ hD')
  rw [hmul, symplectic_denominator_one, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    simp at hden
  refine ⟨k⁻¹, ?_, fun c => ?_⟩
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hden.symm).symm
  · have hz : ζ (σ.symm c) ≠ 0 := by
      intro h0
      have := hζ (σ.symm c)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := hc (σ.symm c)
    rw [hInvAct, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma theta_constant_transform_one :
    HasThetaConstantTransformation M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [symplectic_denominator_one, Matrix.det_one, one_pow], fun c => by
    rw [symplectic_action_one, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma symplectic_action_J (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [symplecticAction2, symplecticNumerator, symplecticDenominator, Matrix.J, h]

private lemma symplectic_denominator_J (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticDenominator (J (Fin g) ℤ) τ = τ := by
  simp [symplecticDenominator, Matrix.J]

private lemma theta_constant_transform_J (hInv : thetaInversionFormula) (hS : thetaCharacteristicShifts)
    (hM : 0 < M) : HasThetaConstantTransformation M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := exists_unit_norm_square_root (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine theta_transform_of_injective_lifts hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (fin_fun_eq_of_dvd_sub fun j => ?_) (fin_fun_eq_of_dvd_sub h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, norm_exp_two_pi_I_mul_real, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [symplectic_denominator_J, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [symplectic_action_J, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma symplectic_action_translation (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [symplecticAction2, symplecticNumerator, symplecticDenominator]

private lemma symplectic_denominator_translation (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : symplecticDenominator (fromBlocks 1 B 0 1) τ = 1 := by
  simp [symplecticDenominator]

private lemma int_matrix_mul_vec_div_level (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma theta_constant_transform_translation (hSymmCase2 : thetaTranslationFormula) (hS : thetaCharacteristicShifts)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    HasThetaConstantTransformation M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine theta_transform_of_injective_lifts hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => norm_exp_eq_one_of_re_eq_zero (by simp))
    (fun τ hτ => ⟨1, by rw [symplectic_denominator_translation, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := fin_fun_eq_of_dvd_sub h1
    subst ha
    refine Prod.ext rfl (fin_fun_eq_of_dvd_sub fun j => ?_)
    convert h2 j using 1
    ring
  · have e1 : (fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      funext j
      simp
    have e2 : (fun j => ((((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j +
        m * B j j : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        (fun j => ((c.2 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + B.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + fun j => (B j j : ℝ) / 2 := by
      funext j
      simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, add_div, Finset.sum_div, mul_div_assoc]
      push_cast
      field_simp
    rw [symplectic_action_translation, (hS g).2.2, hSymmCase2 g τ hτ B hB, one_mul, e1, e2]

private lemma dvd_sub_of_left_inverse_mul_vec (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma theta_constant_transform_basis_change (hUnitCase3 : thetaUnimodularFormula) (hS : thetaCharacteristicShifts)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    HasThetaConstantTransformation M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have hDetNormOne : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := exists_unit_norm_square_root _ hDetNormOne
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symplecticDenominator (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [symplecticDenominator]
  have hInvTranspose : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← matrix_map_int_cast_mul2, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symplecticAction2 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [symplecticAction2, hden, hInvTranspose]
    simp [symplecticNumerator]
  have hInvCast : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← matrix_map_int_cast_mul2, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine theta_transform_of_injective_lifts hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (fin_fun_eq_of_dvd_sub (dvd_sub_of_left_inverse_mul_vec Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (fin_fun_eq_of_dvd_sub (dvd_sub_of_left_inverse_mul_vec U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, hUnitCase3 g τ hτ U hU, hInvCast, ← Matrix.transpose_map, e1, e1,
      int_matrix_mul_vec_div_level, int_matrix_mul_vec_div_level, mul_inv_cancel₀ hw0, one_mul]

public theorem theta_transform_of_generator_formulas : transformationFromGenerators := by
  intro hInv hSymmCase2 hUnitCase3 hS hT hReduction40 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, HasThetaConstantTransformation M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (hT g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact theta_constant_transform_J hInv hS hM
    · rw [hy]
      exact theta_constant_transform_translation hSymmCase2 hS hM2 hM B hB
    · rw [hy]
      exact theta_constant_transform_basis_change hUnitCase3 hS hM U hU
  | one => exact theta_constant_transform_one
  | mul y z _ _ hy hz => exact theta_constant_transform_mul hReduction40 y.2 z.2 hy hz
  | inv y _ hy =>
    have hMulEq : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact theta_constant_transform_right_inv hReduction40 y.2 (y⁻¹).2 hMulEq hy

end ArithmeticCore.AbelianHeights2
