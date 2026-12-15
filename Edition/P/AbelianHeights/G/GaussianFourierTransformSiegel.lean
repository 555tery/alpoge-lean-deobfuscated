/- Reading edition
Computes the Fourier transform of the Gaussian exp(πi xᵀτx) for Siegel-type τ by
simultaneous real diagonalization and a linear change of variables in the integral.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MeasureTheory

private theorem exists_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ O : Matrix n n ℝ, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ A = O * diagonal hA.eigenvalues * Oᵀ := by
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]

private theorem det_ne_zero_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O * Oᵀ = 1) : O.det ≠ 0 := by
  intro h
  have := congrArg det hO
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

private theorem exists_simultaneous_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    ∃ (P : Matrix n n ℝ) (μ : n → ℝ), P.det ≠ 0 ∧ Pᵀ * diagonal μ * P = X ∧ Pᵀ * P = Y := by
  obtain ⟨U, hUOrth, -, hYEq⟩ := exists_orthogonal_diagonalization hY.1
  have hd := hY.eigenvalues_pos
  set A : Matrix n n ℝ := diagonal (fun j => √(hY.1.eigenvalues j)) * Uᵀ with hADef
  have hAtA : Aᵀ * A = Y := by
    rw [hYEq, hADef, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 3
    funext j
    exact Real.mul_self_sqrt (hd j).le
  have hDetNe : A.det ≠ 0 := by
    rw [hADef, det_mul, det_diagonal, det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (det_ne_zero_of_orthogonal hUOrth)
    exact (Real.sqrt_pos.mpr (hd j)).ne'
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hDetNe)
  set M : Matrix n n ℝ := (A⁻¹)ᵀ * X * A⁻¹ with hMDef
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hMDef, transpose_mul, transpose_mul,
      transpose_transpose, hX, Matrix.mul_assoc]
  obtain ⟨V, hV1, -, hVEq⟩ := exists_orthogonal_diagonalization hM
  refine ⟨Vᵀ * A, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul, det_transpose]
    exact mul_ne_zero (det_ne_zero_of_orthogonal hV1) hDetNe
  · have hAtInvT : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, hBA, transpose_one]
    calc (Vᵀ * A)ᵀ * diagonal hM.eigenvalues * (Vᵀ * A)
        = Aᵀ * (V * diagonal hM.eigenvalues * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ * X * (A⁻¹ * A)     := by
          rw [← hVEq, hMDef]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hAtInvT, hBA, Matrix.one_mul, Matrix.mul_one]
  · calc (Vᵀ * A)ᵀ * (Vᵀ * A) = Aᵀ * (V * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Y := by rw [hV1, Matrix.mul_one, hAtA]

private theorem exists_real_congruence_diag_siegel {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) :
    ∃ (P : Matrix (Fin g) (Fin g) ℝ) (μ : Fin g → ℝ), P.det ≠ 0 ∧
      τ = (P.map ofRealHom)ᵀ * diagonal (fun j => (μ j : ℂ) + I) * P.map ofRealHom := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hτ.1.eq]
  obtain ⟨P, μ, hP, hFirstSpec, hSecondSpec⟩ := exists_simultaneous_diagonalization hX hτ.2
  refine ⟨P, μ, hP, ?_⟩
  have hD : diagonal (fun j => (μ j : ℂ) + I) = (diagonal μ).map ofRealHom + I • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have hMapEq12 : ∀ A B : Matrix (Fin g) (Fin g) ℝ,
      (A.map ofRealHom) * (B.map ofRealHom) = (A * B).map ofRealHom := fun A B =>
    (Matrix.map_mul).symm
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← transpose_map, hMapEq12, hMapEq12, hMapEq12, hFirstSpec, hSecondSpec]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, ofRealHom_eq_coe, smul_eq_mul]
  rw [mul_comm, re_add_im]

private theorem dotProduct_transpose_mul_mul {n : Type*} [Fintype n]
    (A D : Matrix n n ℂ) (v : n → ℂ) :
    v ⬝ᵥ (Aᵀ * D * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ D *ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem integral_linear_change_of_vars {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.det ≠ 0) {G : (n → ℝ) → ℂ} (hG : Continuous G) :
    ∫ x, G (P *ᵥ x) = (|P.det|⁻¹ : ℝ) • ∫ y, G y := by
  have hMapEq12 := Real.map_matrix_volume_pi_eq_smul_volume_pi hP
  have hcont : Continuous (toLin' P) := LinearMap.continuous_of_finiteDimensional _
  calc ∫ x, G (P *ᵥ x) = ∫ y, G y ∂(Measure.map (toLin' P) volume) := by
        rw [integral_map hcont.aemeasurable hG.aestronglyMeasurable]
        rfl
    _ = _ := by
        rw [hMapEq12, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem gaussian_fourier_transform_siegel : gaussianFourierIdentity := by
  intro g τ hτ
  obtain ⟨P, μ, hP, rfl⟩ := exists_real_congruence_diag_siegel hτ
  set pComplex := P.map ofRealHom with hPc
  set w : Fin g → ℂ := fun j => -(I * ((μ j : ℂ) + I)) with hw
  set b : Fin g → ℂ := fun j => (Real.pi : ℂ) * w j with hb
  have hShiftNe : ∀ j, (μ j : ℂ) + I ≠ 0 := fun j h => by
    simpa using congrArg Complex.im h
  have hw0 : ∀ j, w j ≠ 0 := fun j => neg_ne_zero.mpr (mul_ne_zero I_ne_zero (hShiftNe j))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbRePos : ∀ j, 0 < (b j).re := fun j => by
    simp [hb, hw, mul_add, Real.pi_pos]
  have hDetCast : pComplex.det = (P.det : ℂ) := (RingHom.map_det ofRealHom P).symm
  have hSqrtSq : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := fun z => by
    rw [← cpow_nat_mul]; norm_num
  refine ⟨((|P.det| : ℝ) : ℂ) * ∏ j, ((Real.pi / b j) ^ (1 / 2 : ℂ))⁻¹, ?_, ?_⟩
  · have hneg : -(I • (pComplexᵀ * diagonal (fun j => (μ j : ℂ) + I) * pComplex)) =
        pComplexᵀ * diagonal w * pComplex := by
      have hDiagW : diagonal w = -(I • diagonal (fun j => (μ j : ℂ) + I)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp [hw]
        · simp [diagonal_apply_ne _ h]
      rw [hDiagW, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hneg, det_mul, det_mul, det_transpose, det_diagonal, hDetCast, mul_pow, ← Finset.prod_pow]
    simp only [inv_pow, hSqrtSq, hb, div_mul_cancel_left₀ hpi, inv_inv]
    rw [← ofReal_pow, sq_abs, ofReal_pow]
    ring
  · intro ξ
    set xiPrime : Fin g → ℂ := fun j => (ξ j : ℂ) with hNormalizedChart
    set η := (pComplexᵀ)⁻¹ *ᵥ xiPrime with hη
    set c : Fin g → ℂ := fun j => -(2 * Real.pi * I * η j) with hc
    have hTransposeDetUnit : IsUnit pComplexᵀ.det := by
      rw [det_transpose, hDetCast]
      exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr hP)
    have hy : ∀ x : Fin g → ℝ,
        (fun j => ((P *ᵥ x) j : ℂ)) = pComplex *ᵥ (fun j => (x j : ℂ)) := fun x => by
      funext j
      exact RingHom.map_mulVec ofRealHom P x j
    have hDotXi : ∀ x : Fin g → ℝ,
        (fun j => (x j : ℂ)) ⬝ᵥ xiPrime = (fun j => ((P *ᵥ x) j : ℂ)) ⬝ᵥ η := fun x => by
      rw [hy, hη, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
        mul_nonsing_inv _ hTransposeDetUnit, vecMul_one]
    have hDotEq : ∀ x : Fin g → ℝ, (fun j => (x j : ℂ)) ⬝ᵥ
        (pComplexᵀ * diagonal (fun j => (μ j : ℂ) + I) * pComplex) *ᵥ (fun j => (x j : ℂ)) =
          ∑ j, ((μ j : ℂ) + I) * ((P *ᵥ x) j : ℂ) ^ 2 := fun x => by
      rw [dotProduct_transpose_mul_mul, ← hy]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    set G : (Fin g → ℝ) → ℂ := fun v => cexp (-∑ j, b j * (v j : ℂ) ^ 2 + ∑ j, c j * v j)
      with hG
    have hGCont : Continuous G := by fun_prop
    have hint : ∀ x : Fin g → ℝ,
        cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ
          (pComplexᵀ * diagonal (fun j => (μ j : ℂ) + I) * pComplex) *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ xiPrime)) = G (P *ᵥ x) := fun x => by
      rw [hDotEq x, hDotXi x, hG]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, hw, hc]
      ring
    simp_rw [hint]
    rw [integral_linear_change_of_vars hP hGCont, hG, GaussianFourier.integral_cexp_neg_sum_mul_add hbRePos c]
    have hDiagInv : (diagonal fun j => (μ j : ℂ) + I)⁻¹ = diagonal fun j => ((μ j : ℂ) + I)⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact inv_mul_cancel₀ (hShiftNe j)
    have hQuadForm : xiPrime ⬝ᵥ (pComplexᵀ * diagonal (fun j => (μ j : ℂ) + I) * pComplex)⁻¹ *ᵥ xiPrime =
        ∑ j, ((μ j : ℂ) + I)⁻¹ * η j ^ 2 := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDiagInv, ← Matrix.mul_assoc,
        show pComplex⁻¹ = ((pComplexᵀ)⁻¹)ᵀ by rw [← transpose_nonsing_inv, transpose_transpose],
        dotProduct_transpose_mul_mul, ← hη]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    have hCoeffRatio : ∀ j, c j ^ 2 / (4 * b j) = -(Real.pi * I * (((μ j : ℂ) + I)⁻¹ * η j ^ 2)) := by
      intro j
      simp only [hb, hw, hc]
      field_simp
      ring
    rw [hQuadForm, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun j _ => hCoeffRatio j,
      Complex.exp_sum, Finset.prod_mul_distrib, mul_inv, Finset.prod_inv_distrib, inv_inv,
      Complex.real_smul, ofReal_inv, mul_assoc]

end ArithmeticCore.AbelianHeights2
