/- Reading edition
Represents multiplication by algebraic integers using integral block matrices, proves
compatibility with rational extension and injectivity for nonzero scalars, and bounds
logarithmic matrix height.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination
open scoped Kronecker

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n]
  (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]

def integralScalarMatrix (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := restrictScalarsMatrix ω (a • (1 : Matrix ι ι (𝓞 𝔽)))

private theorem restrict_scalars_scalar_matrix {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis n R S) (x : S) :
    restrictScalarsMatrix b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix, Matrix.kroneckerMap_apply]
  · simp [restrictScalarsMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable {ι}

omit [DecidableEq n] in
private theorem rational_repr_eq_integral_repr {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]

private theorem cast_left_mul_matrix_eq {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    intMatrixCast ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [intMatrixCast, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← rational_repr_eq_integral_repr ω hb (a * ω i)]
  rfl

variable [Fintype ι]

theorem integral_scalar_matrix_mul (a b : 𝓞 𝔽) : integralScalarMatrix ω ι (a * b) =
    integralScalarMatrix ω ι a * integralScalarMatrix ω ι b := by
  simp only [integralScalarMatrix, restrict_scalars_scalar_matrix, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]

theorem integral_scalar_matrix_int_cast (q : ℤ) : integralScalarMatrix ω ι (q : 𝓞 𝔽) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [integralScalarMatrix, restrict_scalars_scalar_matrix, hq, map_zsmul, map_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]

theorem cast_integral_scalar_matrix (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    intMatrixCast ℚ (integralScalarMatrix ω ι a) = restrictScalarsMatrix b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [integralScalarMatrix, restrict_scalars_scalar_matrix, restrict_scalars_scalar_matrix, ← cast_left_mul_matrix_eq ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [intMatrixCast, Matrix.kroneckerMap_apply]
  · simp [intMatrixCast, Matrix.kroneckerMap_apply, h]

theorem scalar_matrix_mul_vec_injective {a : 𝓞 𝔽} (ha : a ≠ 0) :
    Function.Injective (integralScalarMatrix ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have hMulVecBlock : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (integralScalarMatrix ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [integralScalarMatrix, restrict_scalars_scalar_matrix, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← hMulVecBlock, ← hMulVecBlock, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'

private theorem matrix_height_le_of_entry_bound {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (matrixHeight t : ℝ) ≤ B := by
  have hle : matrixHeight t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)

omit [DecidableEq n] in
private theorem exists_repr_bound_mul_house : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤
    C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set intBasis := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hReprBound : ∀ (x : 𝓞 𝔽) j, |(intBasis.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        integralBasis_repr_apply] at h
    have h' : |(intBasis.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (intBasis j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (intBasis.repr x j : ℝ) * ω.repr (intBasis j) k := by
    have h := congrArg (fun y => ω.repr y k) (intBasis.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  calc |∑ j, (intBasis.repr x j : ℝ) * ω.repr (intBasis j) k|
      ≤ ∑ j, |(intBasis.repr x j : ℝ) * ω.repr (intBasis j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (intBasis j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hReprBound x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (intBasis j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (intBasis j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring

theorem log_scalar_matrix_height_le :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (matrixHeight (integralScalarMatrix ω ι a)) ≤ logHouse a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := exists_repr_bound_mul_house ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hKEq
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(integralScalarMatrix ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hHouseMulLe : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have hHouseNonneg4 := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : integralScalarMatrix ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [integralScalarMatrix, restrict_scalars_scalar_matrix, Matrix.kroneckerMap_apply,
            Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hHouseMulLe hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hKEq]; linarith) hHouseNonneg4
    · have e : integralScalarMatrix ω ι a (k, k') (i, i') = 0 := by
        simp [integralScalarMatrix, restrict_scalars_scalar_matrix, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) hHouseNonneg4
  have hsup := matrix_height_le_of_entry_bound (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ logHouse a := Real.log_nonneg (le_max_left _ _)
  have hLogKNonneg : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (matrixHeight (integralScalarMatrix ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have hHouseNonneg4 : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (matrixHeight (integralScalarMatrix ω ι a)) ≤ Real.log (K * house (a : 𝔽)) :=
          Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) hHouseNonneg4.ne'
      _ ≤ Real.log K + logHouse a := by
          gcongr
          exact Real.log_le_log hHouseNonneg4 (le_max_right _ _)
      _ = logHouse a + Real.log K := add_comm _ _

theorem rowLogCost_le_sizeLogCost {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    logRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold logRowSupport
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArithmeticCore.NumberFields
