/- Reading edition
Combines determinant estimates with uniqueness from initial vanishing to derive bounded
interpolation data for exponential polynomials with distinct nonzero bases.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

section
variable {K : Type} [Field K]

private theorem is_integral_with_house_bound_mono {R S : ℝ} {x : K} (h : IsIntegralWithHouseBound R x) (hRS : R ≤ S) :
    IsIntegralWithHouseBound S x := ⟨h.1, fun σ => (h.2 σ).trans hRS⟩

private theorem is_integral_with_house_bound_mul {R S : ℝ} {x y : K} (hR : 0 ≤ R) (h : IsIntegralWithHouseBound R x)
    (h' : IsIntegralWithHouseBound S y) : IsIntegralWithHouseBound (R * S) (x * y) :=
  ⟨h.1.mul h'.1, fun σ => by
    rw [map_mul, norm_mul]; exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) hR⟩

private theorem is_integral_with_house_bound_pow {R : ℝ} {x : K} (h : IsIntegralWithHouseBound R x) (n : ℕ) :
    IsIntegralWithHouseBound (R ^ n) (x ^ n) :=
  ⟨h.1.pow n, fun σ => by
    rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) n⟩

private theorem integral_embedding_bound_nat_cast (n : ℕ) : IsIntegralWithHouseBound (n : ℝ) (n : K) :=
  ⟨by exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))), fun σ => by simp⟩

end

private theorem integral_embedding_bound_det {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ} {A : Matrix ι ι K}
    (h : ∀ i j, IsIntegralWithHouseBound c (A i j)) :
    IsIntegralWithHouseBound ((Fintype.card ι).factorial * c ^ Fintype.card ι) A.det := by
  refine ⟨IsIntegral.det fun i j => (h i j).1, fun σ => ?_⟩
  rw [RingHom.map_det]
  have := Matrix.det_le (A := σ.mapMatrix A) (abv := NormedField.toAbsoluteValue ℂ) (x := c)
    (fun i j => (h i j).2 σ)
  simpa [nsmul_eq_mul] using this

private theorem exp_poly_zero_of_degree_bounds (hV : ExpPolySumUniquenessSpec) {F : Type} [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F)
    (m : Fin n → ℕ) (P : Fin n → F[X]) (hinj : Function.Injective α) (hNonzero : ∀ i, α i ≠ 0)
    (hm : ∑ i, m i = N) (hP : ∀ i, (P i).degree < m i) (h0 : ∀ k < N, exponentialPolynomialValue α P k = 0) :
    ∀ i, P i = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => P i ≠ 0
  let e := S.equivFin.symm
  have key := hV F N S.card (fun s => α (e s)) (fun s => P (e s))
    (hinj.comp (Subtype.val_injective.comp e.injective)) (fun s => hNonzero _) ?_ ?_
  · intro i
    by_contra hi
    have := key (e.symm ⟨i, by simp [S, hi]⟩)
    simp at this
    exact hi this
  · rw [Equiv.sum_comp e (fun b : S => (P b).natDegree + 1),
      Finset.sum_coe_sort S (fun b => (P b).natDegree + 1), ← hm]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    exact (natDegree_lt_iff_degree_lt (Finset.mem_filter.1 hi).2).2 (hP i)
  · intro k hk
    rw [← h0 k hk]
    unfold exponentialPolynomialValue
    rw [Equiv.sum_comp e (fun b : S => (P b).eval (k : F) * α b ^ k),
      Finset.sum_coe_sort S (fun b => (P b).eval (k : F) * α b ^ k),
      Finset.sum_filter_of_ne (p := fun b => P b ≠ 0) (fun b _ h h0 => h (by rw [h0]; simp))]

theorem interpolation_bound_of_uniqueness : ExpPolyInterpolationFromUnique := by
  classical
  intro hV K _ _ N M n α m b hinj hNonzero hα hm hb
  let ι := (i : Fin n) × Fin (m i)
  have hcard : Fintype.card ι = N := by simp [ι, hm]
  let e : ι ≃ Fin N := Fintype.equivFinOfCardEq hcard
  let V : Matrix ι ι K := fun k p => ((e k : ℕ) : K) ^ (p.2 : ℕ) * α p.1 ^ (e k : ℕ)
  let poly : (ι → K) → Fin n → K[X] := fun v i => ∑ j : Fin (m i), C (v ⟨i, j⟩) * X ^ (j : ℕ)
  have hdeg : ∀ v i, (poly v i).degree < m i := fun v i => degree_sum_fin_lt _
  have hRealization : ∀ v k, exponentialPolynomialValue α (poly v) (e k) = V.mulVec v k := by
    intro v k
    simp only [exponentialPolynomialValue, poly, Matrix.mulVec, dotProduct, V, eval_finsetSum, Finset.sum_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  have hSelection : ∀ v i (j : Fin (m i)), (poly v i).coeff j = v ⟨i, j⟩ := by
    intro v i j
    simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun l _ hl => if_neg fun h => hl (Fin.ext h.symm)) (by simp)]
    simp
  have hD : V.det ≠ 0 := by
    intro h
    obtain ⟨v, hvNe, hNz2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have := exp_poly_zero_of_degree_bounds hV N n α m (poly v) hinj hNonzero hm (hdeg v) (fun k hk => by
      have := hRealization v (e.symm ⟨k, hk⟩)
      rw [hNz2] at this
      simpa using this)
    exact hvNe (funext fun p => by rw [← hSelection v p.1 p.2, this]; simp)
  have hM : (1 : ℝ) ≤ M + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hVIntegral : ∀ k p, IsIntegralWithHouseBound ((N : ℝ) ^ N * (M + 1) ^ N) (V k p) := by
    intro k p
    have hk := (e k).2
    have hj : (p.2 : ℕ) ≤ N := p.2.2.le.trans (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    refine is_integral_with_house_bound_mul (by positivity) (is_integral_with_house_bound_mono (is_integral_with_house_bound_pow (integral_embedding_bound_nat_cast _) _) ?_)
      (is_integral_with_house_bound_mono (is_integral_with_house_bound_pow (hα _) _) (pow_le_pow_right₀ hM hk.le))
    exact_mod_cast (Nat.pow_le_pow_left hk.le _).trans (Nat.pow_le_pow_right (by omega) hj)
  have hbIntegral : ∀ k, IsIntegralWithHouseBound ((N : ℝ) ^ N * (M + 1) ^ N) ((b k : ℤ) : K) := by
    intro k
    have hk := k.2
    refine ⟨isIntegral_algebraMap (R := ℤ), fun σ => ?_⟩
    have h1 : ‖σ (b k : K)‖ ≤ M := by
      rw [map_intCast, Complex.norm_intCast]; exact_mod_cast hb k
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have h3 : (M + 1 : ℝ) ≤ (M + 1) ^ N := le_self_pow₀ hM (by omega)
    nlinarith
  have hcast : (polyCoeffBound N M : ℝ) =
      (Fintype.card ι).factorial * ((N : ℝ) ^ N * (M + 1) ^ N) ^ Fintype.card ι := by
    rw [hcard]; unfold polyCoeffBound; push_cast; ring
  refine ⟨V.det, poly (V.cramer fun k => (b (e k) : K)), hD, hcast ▸ integral_embedding_bound_det hVIntegral, hdeg _, ?_, ?_⟩
  · intro i j
    by_cases hj : j < m i
    · rw [hSelection _ i ⟨j, hj⟩, Matrix.cramer_apply, hcast]
      refine integral_embedding_bound_det fun k p => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [hbIntegral _, hVIntegral _ _]
    · rw [coeff_eq_zero_of_degree_lt ((hdeg _ i).trans_le (by exact_mod_cast not_lt.1 hj))]
      exact ⟨isIntegral_zero, fun σ => by simp⟩
  · intro k
    have := hRealization (V.cramer fun k => (b (e k) : K)) (e.symm k)
    rw [Matrix.mulVec_cramer] at this
    simpa using this.symm

end ArithmeticCore.Roth2.Subspace2
