/- Reading edition
Combines integral scalar expansions, Frobenius Vandermonde matrices and the scalar defect
formula to establish a conditional reduction dimension result.
-/

import P.NumberFields.C.ComplementaryIdealNormValuationsPart2
import P.NumberFields.M.MultiplicationFrobeniusFactorizationPart2
import P.NumberFields.K.KroneckerImageDimensionDecompositionPart2

open scoped Kronecker
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Matrix ReductionPreservesDimension2

namespace MainResult

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem cast_expand_scalar_eq_kronecker {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    intMatrixCast K (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ leftMulMatrixCast ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [restrictScalarsMatrix, intMatrixCast, leftMulMatrixCast, Matrix.one_apply]
  · simp [restrictScalarsMatrix, intMatrixCast, leftMulMatrixCast, Matrix.one_apply, h]

theorem restrict_scalars_integral_matrix2 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : restrictScalarsMatrix b (toFieldMatrix t) = intMatrixCast ℚ (restrictScalarsMatrix ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [restrictScalarsMatrix, toFieldMatrix, intMatrixCast, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem ring_hom_eq_sum_basis_repr {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem frobenius_row_mul_left_mul_matrix {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : frobeniusVandermonde P ω τ f * leftMulMatrixCast (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * frobeniusVandermonde P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [frobeniusVandermonde, leftMulMatrixCast, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, ring_hom_eq_sum_basis_repr ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end MainResult

open MainResult in
theorem reduction_dimension_of_scalar_defect : ReductionDimensionFromScalarDefect := by
  intro hprime hHyp A 𝔽 _ _ ω E hEmbed π ι _ S
  classical
  obtain ⟨P, hP2⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* algClosureZMod P := Pair.upper_companion ⟨P, hP2⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hP2
  obtain ⟨f, hfProp, hf⟩ := card_residue_eq_prime_pow (P : ℕ) τ
  obtain ⟨a, b, ha0, hBaseCoordNeZero, hTauZero, hva, hvb, hbAux⟩ := exists_uniformizer_and_annihilator (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := leftMulMatrix_factor_vandermonde (P : ℕ) ω τ hf hbAux
  set V := frobeniusVandermonde (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toFieldMatrix, h]
    rw [e, arithmeticAction_smul_apply, arithmeticAction_one_apply]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [toFieldMatrix, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, arithmeticAction_smul_apply, arithmeticAction_one_apply, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have hRedMap : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (intMatrixCast ℚ (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (toFieldMatrix (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, restrict_scalars_integral_matrix2 ω E.b_eq]
  have hstab : ∀ c, BoundedTensorSublattice X (leftMulMatrixCast ω c) := by
    intro c
    rw [BoundedTensorSublattice, ← cast_expand_scalar_eq_kronecker]
    refine (A.red_shift_bounds P _ _).1.trans ?_
    rw [hRedMap]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hDimDiff : ∀ c : 𝓞 𝔽, c ≠ 0 → FiniteRankModel.size2 X - FiniteRankModel.size2 (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S := by
    intro c hc
    have h2 := (A.red_shift_bounds P (restrictScalarsMatrix ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [hRedMap, smul_eq c hc, cast_expand_scalar_eq_kronecker] at h2
    have hidx := hHyp A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FiniteRankModel.size2 X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c))).toReal +
        FiniteRankModel.size2 (X.map ((1 : Matrix ι ι (algClosureZMod P)) ⊗ₖ leftMulMatrixCast ω c)) := by
      rw [FiniteRankModel.size2, hsplit, ENNReal.toReal_add (FiniteRankModel.rel_ne_top _ _) (FiniteRankModel.rel_ne_top _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FiniteRankModel.size2 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hDimX : FiniteRankModel.size2 X = (finrank ℚ 𝔽 : ℝ) * FiniteRankModel.size2 S := by
    rw [hX, A.dim_red, E.st.size2, Fintype.card_fin]
  have hDimNonneg : 0 ≤ FiniteRankModel.size2 S := ENNReal.toReal_nonneg
  have hDimPow : ∀ i : ℕ, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [blockDiagonalMatrix, residueBasisMatrix, hτ]
    | succ i ih =>
      rw [← ih, ← hEmbed P (blockDiagonalMatrix ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [blockDiagonalMatrix, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (exists_distinct_frobenius_powers (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (exists_distinct_frobenius_powers (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := dim_map_kronecker_eq_sum (leftMulMatrixCast (K := algClosureZMod P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (frobenius_row_mul_left_mul_matrix ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (V i))) = L := fun i => hDimPow i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hVZero : V * leftMulMatrixCast (K := algClosureZMod P) ω a = 0 := by
    rw [hV, frobenius_row_mul_left_mul_matrix, hTauZero]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hStab := dim_map_add_kernel_le V X hVZero (hstab a)
  have hca := hDimDiff a ha0
  have hC2 := dim_map_factored_le X C V hC
  have hcb := hDimDiff b hBaseCoordNeZero
  have hValA : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hValB : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast hfProp
  show FiniteRankModel.size2 (X.map (residueBasisMatrix ω ⟨P, hP2⟩ ι)) = FiniteRankModel.size2 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FiniteRankModel.size2 S := by nlinarith
  have h2 : (f : ℝ) * FiniteRankModel.size2 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end ArithmeticCore.NumberFields
