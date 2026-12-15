/- Reading edition
Derives Gram determinant identities and bounds from matrix minors, then identifies the
projective quadratic form with the Levi form of the logarithmic squared norm.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Matrix
open scoped ComplexOrder

namespace ArithmeticCore.Hyperbolic2

private theorem norm_sq_eq_star_dot_product {N : ℕ} (v : ComplexVec N) : (normSq2 v : ℂ) = star v ⬝ᵥ v := by
  simp only [normSq2, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem norm_sq_nonneg5 {N : ℕ} (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_sq_pos {N : ℕ} {y : ComplexVec N} (hy : y ≠ 0) : 0 < normSq2 y := by
  refine (norm_sq_nonneg5 y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← norm_sq_eq_star_dot_product, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem det_mul_eq_sum_det_mul_prod {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem row_selection_sum_eq_signed_perm_sum {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem factorial_mul_det_mul_eq_sum_minors {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (det_mul_eq_sum_det_mul_prod A C).trans (row_selection_sum_eq_signed_perm_sum A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem factorial_mul_complex_gram_det {N k : ℕ} (B : Fin k → ComplexVec N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (normSq2 (columnMinor B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, factorial_mul_det_mul_eq_sum_minors]
  unfold normSq2
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (columnMinor B p) := by
    rw [columnMinor, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = columnMinor B p := by
    rw [columnMinor, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem factorial_mul_gram_det_eq_sq_norm {N k : ℕ} (B : Fin k → ComplexVec N) :
    (k.factorial : ℝ) * blockMinGram B = normSq2 (columnMinor B) := by
  have h := congrArg Complex.re (factorial_mul_complex_gram_det B)
  simpa [blockMinGram] using h

private theorem gram_det_pos_iff_linear_independent2 {N k : ℕ} (B : Fin k → ComplexVec N) : 0 < blockMinGram B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ blockMinGram B := by
    have h := factorial_mul_gram_det_eq_sq_norm B
    have : 0 ≤ normSq2 (columnMinor B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have hDetEq15 : G.det = (blockMinGram B : ℂ) := by
    have h1 := factorial_mul_complex_gram_det B
    rw [← factorial_mul_gram_det_eq_sq_norm B] at h1
    have hNonzero : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ hNonzero
    rw [h1]; push_cast; ring
  have hEstimate2 : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← hDetEq15, ← hEstimate2,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem gram_det_change_basis {N k : ℕ} (B : Fin k → ComplexVec N) (M : Matrix (Fin k) (Fin k) ℂ) :
    blockMinGram (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * blockMinGram B := by
  have hMapEq2 : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold blockMinGram
  rw [hMapEq2, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem gram_det_cons_eq_projected_gram2 {N k : ℕ} (y : ComplexVec N) (hy : y ≠ 0) (V : Fin k → ComplexVec N) :
    blockMinGram (Fin.cons y V : Fin (k + 1) → ComplexVec N) =
      normSq2 y * blockMinGram (fun j => V j - (star y ⬝ᵥ V j / (normSq2 y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (normSq2 y : ℂ) with hc
  set W : Fin k → ComplexVec N := fun j => V j - c j • y with hW
  have hny : (normSq2 y : ℂ) ≠ 0 := by
    rw [norm_sq_eq_star_dot_product]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have hDetProd : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → ComplexVec N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := gram_det_change_basis (Fin.cons y V : Fin (k + 1) → ComplexVec N) M
  rw [hDetProd, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold blockMinGram
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_star_dot_product]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← norm_sq_eq_star_dot_product, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem prod_le_arith_mean_pow {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem gram_det_le_mean_sq_norm_pow2 {N k : ℕ} (W : Fin k → ComplexVec N) :
    blockMinGram W ≤ ((∑ j, normSq2 (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hPosSemidef : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (normSq2 (W j) : ℂ) := by simp [Matrix.trace, hG, norm_sq_eq_star_dot_product]
  have hStepError : ∑ j, normSq2 (W j) = ∑ i, hPosSemidef.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans hPosSemidef.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have hDetEq15 : blockMinGram W = ∏ i, hPosSemidef.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [hPosSemidef.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [hDetEq15, hStepError]
  exact prod_le_arith_mean_pow _ hPosSemidef.eigenvalues_nonneg

private theorem sq_norm_orthogonal_component2 {N : ℕ} (y : ComplexVec N) (hy : y ≠ 0) (V : ComplexVec N) :
    normSq2 (V - (star y ⬝ᵥ V / (normSq2 y : ℂ)) • y) = normSq2 y * projectiveMetricSq y V := by
  have hn : (normSq2 y : ℂ) ≠ 0 := by exact_mod_cast (norm_sq_pos hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [norm_sq_eq_star_dot_product (V - _)]
  simp only [projectiveMetricSq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← norm_sq_eq_star_dot_product]
  field_simp
  ring

private theorem levi_log_sq_norm_eq_projective_form (hL : leviFormCalculus) {N : ℕ} (y : ComplexVec N) (hy : y ≠ 0) (V : ComplexVec N) :
    leviForm2 (fun z => Real.log (normSq2 z)) y V = projectiveMetricSq y V := by
  have hpos := norm_sq_pos hy
  have hSqAux : ContDiffAt ℝ 2 (normSq2 : ComplexVec N → ℝ) y := by
    have : ContDiff ℝ 2 (normSq2 : ComplexVec N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have hlog : ContDiffAt ℝ 2 Real.log (normSq2 y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (ComplexVec N) Real.log normSq2 y V hSqAux hlog
  have hd : deriv (deriv Real.log) (normSq2 y) = -(normSq2 y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change leviForm2 (Real.log ∘ normSq2) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, projectiveMetricSq]
  field_simp
  ring

private theorem projective_form_nonneg {N : ℕ} (y V : ComplexVec N) : 0 ≤ projectiveMetricSq y V := by
  by_cases hy : y = 0
  · simp [projectiveMetricSq, hy, normSq2]
  have h := sq_norm_orthogonal_component2 y hy V
  have := norm_sq_nonneg5 (V - (star y ⬝ᵥ V / (normSq2 y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (norm_sq_pos hy)

private theorem projective_metric_le_norm_sq_div {N : ℕ} (y : ComplexVec N) (hy : y ≠ 0) (V : ComplexVec N) :
    projectiveMetricSq y V ≤ normSq2 V / normSq2 y := by
  have h := norm_sq_pos hy
  rw [projectiveMetricSq, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, norm_sq_nonneg5 V]

private theorem projective_form_smul_add_radial {N : ℕ} (y : ComplexVec N) (hy : y ≠ 0) (V : ComplexVec N) (c a : ℂ) (hc : c ≠ 0) :
    projectiveMetricSq (c • y) (c • V + a • y) = projectiveMetricSq y V := by
  have hny : (normSq2 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_sq_pos hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [projectiveMetricSq]
  push_cast
  simp only [norm_sq_eq_star_dot_product, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← norm_sq_eq_star_dot_product] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem initial_condition_of_base : InitialConditionOfBase := by
  intro hL N k
  refine ⟨fun B => ⟨factorial_mul_gram_det_eq_sq_norm B, gram_det_pos_iff_linear_independent2 B, gram_det_change_basis B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨levi_log_sq_norm_eq_projective_form hL y hy V, projective_form_nonneg y V, projective_metric_le_norm_sq_div y hy V,
      fun c a hc => projective_form_smul_add_radial y hy V c a hc⟩⟩⟩
  have hy0 : 0 < normSq2 y := norm_sq_pos hy
  rw [gram_det_cons_eq_projected_gram2 y hy V]
  calc normSq2 y * blockMinGram (fun j => V j - (star y ⬝ᵥ V j / (normSq2 y : ℂ)) • y)
      ≤ normSq2 y * ((∑ j, normSq2 (V j - (star y ⬝ᵥ V j / (normSq2 y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (gram_det_le_mean_sq_norm_pow2 _) hy0.le
    _ = normSq2 y ^ (k + 1) * ((∑ j, projectiveMetricSq y (V j)) / k) ^ k := by
        simp_rw [sq_norm_orthogonal_component2 y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end ArithmeticCore.Hyperbolic2
