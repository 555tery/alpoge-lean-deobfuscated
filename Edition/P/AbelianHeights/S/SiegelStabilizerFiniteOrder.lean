/- Reading edition
Proves a symplectic integer matrix fixing a Siegel point has finite order, via block eigen
relations, unitary conjugation bounds on its powers, and boundedness forcing periodicity.
-/

module
public import P.AbelianHeights.T.ThetaLevelStructureHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex
open scoped MatrixOrder

private lemma norm_entry_unitary_conj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L V R : Matrix ι ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    ‖(L * V * R) i j‖ ≤ ∑ b, ∑ a, ‖L i a‖ * ‖R b j‖ := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hV a b)) (norm_nonneg _)

private lemma exists_pow_eq_one_of_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Matrix ι ι ℤ) (hγ : IsUnit γ) (C : ι → ι → ℝ)
    (hC : ∀ k i j, |(((γ ^ k) i j : ℤ) : ℝ)| ≤ C i j) :
    ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
  have hmem : ∀ k i j, (γ ^ k) i j ∈ Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := by
    intro k i j
    have h1 : (((|(γ ^ k) i j| : ℤ)) : ℝ) ≤ (⌈C i j⌉ : ℝ) := by
      push_cast
      exact (hC k i j).trans (Int.le_ceil _)
    have h2 : |(γ ^ k) i j| ≤ ⌈C i j⌉ := by exact_mod_cast h1
    rw [Finset.mem_Icc]
    exact abs_le.mp h2
  let f : ℕ → (i j : ι) → Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := fun k i j => ⟨(γ ^ k) i j, hmem k i j⟩
  have hPowEq25 : ∀ {a b : ℕ}, f a = f b → a < b → ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
    intro a b hab hlt
    have heq : γ ^ a = γ ^ b := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun hab i) j)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    apply (hγ.pow a).mul_left_cancel
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
  obtain ⟨a, b, hNe, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hNe with h | h
  · exact hPowEq25 hab h
  · exact hPowEq25 hab.symm h

variable {g : ℕ}

private lemma isUnit_det_of_fixed {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hfix : siegelAction γ τ = τ) :
    IsUnit (siegelDenominator γ τ).det := by
  by_contra h
  rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨i⟩⟩
  · exact h (by rw [det_isEmpty]; exact isUnit_one)
  have h0 : τ = 0 := by
    rw [← hfix, siegelAction, nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero]
  have hpos := hτ.2.diag_pos (i := i)
  simp [h0] at hpos

private lemma fixed_point_block_eq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (hfix : siegelAction γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * siegelDenominator γ τ := by
  have hBlockEq : ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
      (siegelDenominator γ τ)⁻¹ = τ := hfix
  calc _ = ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
        (siegelDenominator γ τ)⁻¹ * siegelDenominator γ τ :=
        (nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_fixed hτ hfix)).symm
    _ = τ * siegelDenominator γ τ := by rw [hBlockEq]

private lemma blockDiag_conj_toBlocks11 (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Y Z : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks Y 0 0 Z)ᴴ * M * fromBlocks Y 0 0 Z).toBlocks₁₁ = Yᴴ * M.toBlocks₁₁ * Y := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

private lemma period_conj_J_toBlocks11 (τ σ : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks τ σ 1 1)ᴴ * J (Fin g) ℂ * fromBlocks τ σ 1 1).toBlocks₁₁ = τ - τᴴ := by
  simp [J, fromBlocks_conjTranspose, fromBlocks_multiply]
  abel


private lemma block_eigen_relation (Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (hΓ : Γ.map (starRingEnd ℂ) = Γ) (τ Y : Matrix (Fin g) (Fin g) ℂ)
    (h1 : Γ.toBlocks₁₁ * τ + Γ.toBlocks₁₂ = τ * Y) (h2 : Γ.toBlocks₂₁ * τ + Γ.toBlocks₂₂ = Y) :
    Γ * fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 =
      fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 *
        fromBlocks Y 0 0 (Y.map (starRingEnd ℂ)) := by
  have hA : Γ.toBlocks₁₁.map (starRingEnd ℂ) = Γ.toBlocks₁₁ := congrArg toBlocks₁₁ hΓ
  have hB : Γ.toBlocks₁₂.map (starRingEnd ℂ) = Γ.toBlocks₁₂ := congrArg toBlocks₁₂ hΓ
  have hC : Γ.toBlocks₂₁.map (starRingEnd ℂ) = Γ.toBlocks₂₁ := congrArg toBlocks₂₁ hΓ
  have hD : Γ.toBlocks₂₂.map (starRingEnd ℂ) = Γ.toBlocks₂₂ := congrArg toBlocks₂₂ hΓ
  have h1Conj := congrArg (starRingEnd ℂ).mapMatrix h1
  have h2' := congrArg (starRingEnd ℂ).mapMatrix h2
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, hA, hB] at h1Conj
  simp only [map_add, RingHom.mapMatrix_apply, map_mul, hC, hD] at h2'
  conv_lhs => rw [← fromBlocks_toBlocks Γ]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [h1, h2, h1Conj, h2']

theorem stabilizer_finite_order : stabilizerFiniteOrder := by
  intro g γ τ hγ hτ hfix
  set Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := γ.map (Int.cast : ℤ → ℂ) with hGammaDef
  set Y := siegelDenominator γ τ with hYDef
  have hYUnit : IsUnit Y.det := isUnit_det_of_fixed hτ hfix
  have hConjEq3 : Γ.map (starRingEnd ℂ) = Γ := by
    ext i j
    simp [hGammaDef]
  have hConjTranspose : Γᴴ = Γᵀ := by
    ext i j
    simp [hGammaDef, conjTranspose_apply]
  have hSymplectic : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ := by
    have := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
    simpa [hGammaDef] using this
  set Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1
    with hQDef
  set blockY : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks Y 0 0 (Y.map (starRingEnd ℂ))
    with hBlockEq2
  have hQ : Γ * Q = Q * blockY :=
    block_eigen_relation Γ hConjEq3 τ Y (fixed_point_block_eq hτ hfix) rfl
  have hM : Qᴴ * J (Fin g) ℂ * Q = blockYᴴ * (Qᴴ * J (Fin g) ℂ * Q) * blockY := by
    calc Qᴴ * J (Fin g) ℂ * Q = Qᴴ * (Γᵀ * J (Fin g) ℂ * Γ) * Q := by rw [hSymplectic]
      _ = (Γ * Q)ᴴ * J (Fin g) ℂ * (Γ * Q) := by
        rw [conjTranspose_mul, hConjTranspose]; simp only [Matrix.mul_assoc]
      _ = blockYᴴ * (Qᴴ * J (Fin g) ℂ * Q) * blockY := by
        rw [hQ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hY : Yᴴ * (τ - τᴴ) * Y = τ - τᴴ := by
    have := congrArg toBlocks₁₁ hM
    rw [blockDiag_conj_toBlocks11, period_conj_J_toBlocks11] at this
    exact this.symm
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.2.posSemidef.nonneg
  set B : Matrix (Fin g) (Fin g) ℂ := R.map ((↑) : ℝ → ℂ) with hBEq8
  have hsym : ∀ i j, τ j i = τ i j := fun i j => by simpa using congrFun₂ hτ.1 i j
  have hTauConj : τᴴ = τ.map (starRingEnd ℂ) := by
    ext i j
    simp [conjTranspose_apply, hsym]
  have hT : τ - τᴴ = (2 * I) • (Bᴴ * B) := by
    ext i j
    have hij := congrFun₂ hR i j
    simp only [Matrix.map_apply, star_eq_conjTranspose, mul_apply, conjTranspose_apply,
      star_trivial] at hij
    simp only [Matrix.sub_apply, conjTranspose_apply, hsym, Matrix.smul_apply, mul_apply, hBEq8,
      Matrix.map_apply, smul_eq_mul, RCLike.star_def, Complex.sub_conj, hij]
    push_cast
    simp only [Complex.conj_ofReal]
    ring
  have hRDetNe : R.det ≠ 0 := by
    have hpos := hτ.2.det_pos
    rw [hR, det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial] at hpos
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hBDetEq : B.det = (R.det : ℂ) := by rw [hBEq8]; exact (Complex.ofRealHom.map_det R).symm
  have hBDetNe : B.det ≠ 0 := by rw [hBDetEq]; exact_mod_cast hRDetNe
  have hBDetUnit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBDetNe
  have hUnitDet : IsUnit Bᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hBDetNe)
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hYInvariant : Yᴴ * (Bᴴ * B) * Y = Bᴴ * B := by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul] at hY
    exact smul_right_injective _ hI hY
  set U := B * Y * B⁻¹ with hUEq10
  have hUnitary : Uᴴ * U = 1 := by
    have e : Uᴴ * U = (Bᴴ)⁻¹ * (Yᴴ * (Bᴴ * B) * Y * B⁻¹) := by
      simp only [hUEq10, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]
    rw [e, hYInvariant, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hUnitDet, mul_nonsing_inv _ hBDetUnit]
  set V : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks U 0 0 (U.map (starRingEnd ℂ))
    with hVDef
  have hV : V ∈ unitaryGroup (Fin g ⊕ Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUc : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
      have : (U.map (starRingEnd ℂ))ᴴ = Uᴴ.map (starRingEnd ℂ) := by
        ext i j
        simp [conjTranspose_apply]
      rw [this, ← Matrix.map_mul, hUnitary]
      simp
    rw [hVDef, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hUnitary, hUc]
  set E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks B 0 0 (B.map (starRingEnd ℂ))
    with hEEq
  have hUBEq : U * B = B * Y := by rw [hUEq10, nonsing_inv_mul_cancel_right _ _ hBDetUnit]
  have hEIntertwine : E * blockY = V * E := by
    have hConjEq := congrArg (starRingEnd ℂ).mapMatrix hUBEq
    simp only [map_mul, RingHom.mapMatrix_apply] at hConjEq
    rw [hEEq, hBlockEq2, hVDef, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hUBEq, hConjEq]
  have hQDetUnit : IsUnit Q.det := by
    rw [hQDef, det_fromBlocks_one₂₂, Matrix.mul_one, ← hTauConj, hT, det_smul, det_mul,
      det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ hI) (mul_ne_zero (star_ne_zero.mpr hBDetNe) hBDetNe))
  have hEDetUnit : IsUnit E.det := by
    rw [hEEq, det_fromBlocks_zero₂₁]
    have : (B.map (starRingEnd ℂ)).det = starRingEnd ℂ B.det := ((starRingEnd ℂ).map_det B).symm
    rw [this]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hBDetNe ((map_ne_zero _).mpr hBDetNe))
  have hPowEq25 : ∀ k : ℕ, Γ ^ k = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by
    intro k
    have h1 : Q * blockY ^ k = Γ ^ k * Q :=
      SemiconjBy.pow_right (show SemiconjBy Q blockY Γ from hQ.symm) k
    have h2 : E * blockY ^ k = V ^ k * E := SemiconjBy.pow_right (show SemiconjBy E blockY V from hEIntertwine) k
    have h3 : blockY ^ k = E⁻¹ * (V ^ k * E) := by rw [← h2, nonsing_inv_mul_cancel_left _ _ hEDetUnit]
    calc Γ ^ k = Γ ^ k * Q * Q⁻¹ := (mul_nonsing_inv_cancel_right _ _ hQDetUnit).symm
      _ = Q * blockY ^ k * Q⁻¹ := by rw [h1]
      _ = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by rw [h3]; simp only [Matrix.mul_assoc]
  have hGammaUnit : IsUnit γ := (isUnit_iff_isUnit_det γ).mpr (SymplecticGroup.symplectic_det hγ)
  refine exists_pow_eq_one_of_bounded γ hGammaUnit
    (fun i j => ∑ b, ∑ a, ‖(Q * E⁻¹) i a‖ * ‖(E * Q⁻¹) b j‖) fun k i j => ?_
  have hk : (γ ^ k).map (Int.cast : ℤ → ℂ) = Γ ^ k := by
    simpa [hGammaDef] using map_pow (Int.castRingHom ℂ).mapMatrix γ k
  have := norm_entry_unitary_conj_le (Q * E⁻¹) (V ^ k) (E * Q⁻¹) (pow_mem hV k) i j
  rw [← hPowEq25 k, ← hk, Matrix.map_apply, Complex.norm_intCast] at this
  exact this

end ArithmeticCore.AbelianHeights2
