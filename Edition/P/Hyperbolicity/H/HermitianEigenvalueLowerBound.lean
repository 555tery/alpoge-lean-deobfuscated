/- Reading edition
Turns a determinant weighted trace inequality for a Hermitian matrix into positivity of
eigenvalues and a lower bound c/Λ^{n−1} on each, via eigenvector diagonalisation.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

open Matrix

namespace ArithmeticCore.Hyperbolic2

private theorem pos_and_prod_ge_of_weighted_sum {n : ℕ} (μ : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ s : Fin n → ℝ, (∀ j, 0 < s j) → 1 < c * ∏ j, s j → (n : ℝ) ≤ ∑ j, s j * μ j) :
    (∀ j, 0 < μ j) ∧ (0 < n → c ≤ ∏ j, μ j) := by
  have hpos : ∀ k, 0 < μ k := by
    intro k
    by_contra hk
    push Not at hk
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
    set S := ∑ j, |μ j| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
    set ε : ℝ := n / (2 * (S + 1)) with hε
    have hε0 : 0 < ε := by positivity
    set R : ℝ := 2 / (c * ε ^ (n - 1)) with hR
    have hRBound : 0 < R := by positivity
    set s : Fin n → ℝ := fun j => if j = k then R else ε with hs
    have hSPos3 : ∀ j, 0 < s j := fun j => by
      simp only [hs]; split_ifs
      · exact hRBound
      · exact hε0
    have hProd14 : ∏ j, s j = R * ε ^ (n - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have : ∏ j ∈ Finset.univ.erase k, s j = ∏ _j ∈ Finset.univ.erase k, ε :=
        Finset.prod_congr rfl fun j hj => by simp [hs, Finset.ne_of_mem_erase hj]
      rw [this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin]
      simp [hs]
    have h1 : 1 < c * ∏ j, s j := by
      rw [hProd14, hR, div_mul_eq_mul_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
      have : 0 < c * ε ^ (n - 1) := by positivity
      nlinarith
    have hsum : ∑ j, s j * μ j ≤ ε * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = k
      · subst hj
        have : s j * μ j ≤ 0 := by
          simp only [hs, ↓reduceIte]; exact mul_nonpos_of_nonneg_of_nonpos hRBound.le hk
        exact this.trans (mul_nonneg hε0.le (abs_nonneg _))
      · simp only [hs, hj, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le
    have hlt : ε * S < n := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [h s hSPos3 h1]
  refine ⟨hpos, fun hn => ?_⟩
  by_contra hP
  push Not at hP
  set P := ∏ j, μ j with hPEq
  have hP0 : 0 < P := Finset.prod_pos fun j _ => hpos j
  have hNonneg6 : 0 ≤ (P + c) / (2 * c) := by positivity
  have hb1 : (P + c) / (2 * c) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  set a : ℝ := ((P + c) / (2 * c)) ^ ((n : ℝ)⁻¹) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hA7 : a < 1 := Real.rpow_lt_one hNonneg6 hb1 (by positivity)
  have han : a ^ n = (P + c) / (2 * c) := Real.rpow_inv_natCast_pow hNonneg6 hn.ne'
  have hCompare : 1 < c * ∏ j, a / μ j := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, han, ← hPEq]
    rw [show c * ((P + c) / (2 * c) / P) = (P + c) / (2 * P) by field_simp]
    rw [one_lt_div (by positivity)]; linarith
  have hsum : ∑ j, a / μ j * μ j = n * a := by
    rw [Finset.sum_congr rfl fun j _ => div_mul_cancel₀ a (hpos j).ne', Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := h (fun j => a / μ j) (fun j => div_pos ha0 (hpos j)) hCompare
  rw [hsum] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

private theorem eigenvalue_ge_of_prod_and_sum {n : ℕ} (μ : Fin n → ℝ) {c Λ : ℝ} (hμ : ∀ j, 0 < μ j)
    (hProd14 : c ≤ ∏ j, μ j) (hsum : ∑ j, μ j ≤ Λ) (i : Fin n) : c / Λ ^ (n - 1) ≤ μ i := by
  have hle : ∀ j, μ j ≤ Λ := fun j =>
    (Finset.single_le_sum (fun k _ => (hμ k).le) (Finset.mem_univ j)).trans hsum
  have hΛ : 0 < Λ := (hμ i).trans_le (hle i)
  have hRest : ∏ j ∈ Finset.univ.erase i, μ j ≤ Λ ^ (n - 1) := by
    calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, Λ :=
          Finset.prod_le_prod₀ (fun j _ => (hμ j).le) (fun j _ => hle j)
      _ = Λ ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
  rw [div_le_iff₀ (pow_pos hΛ _)]
  calc c ≤ ∏ j, μ j := hProd14
    _ = μ i * ∏ j ∈ Finset.univ.erase i, μ j := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ μ i * Λ ^ (n - 1) := mul_le_mul_of_nonneg_left hRest (hμ i).le

private theorem quadratic_form_eq_eigen_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (v : ComplexVec n) : (star v ⬝ᵥ H *ᵥ v).re =
      ∑ i, hH.eigenvalues i * ‖(star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) i‖ ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hw : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← hU, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hw]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.star_def, mul_left_comm,
    Complex.conj_mul', Complex.re_ofReal_mul]
  norm_cast

private theorem normSq_eigenvectorUnitary_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (v : ComplexVec n) :
    normSq2 (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) = normSq2 v := by
  have key : ∀ x : ComplexVec n, normSq2 x = (star x ⬝ᵥ x).re := fun x => by
    simp only [normSq2, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    norm_cast
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hw : star v ᵥ* U = star (star U *ᵥ v) := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [key, key, ← hw, ← dotProduct_mulVec, mulVec_mulVec, hU,
    mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2, one_mulVec]

private theorem sum_basis_quadratic_eq_eigen_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    ∑ j, (star (restrictToVar j) ⬝ᵥ H *ᵥ restrictToVar j).re = ∑ i, hH.eigenvalues i := by
  have h : ∀ j, star (restrictToVar j) ⬝ᵥ H *ᵥ restrictToVar j = H j j := fun j => by
    simp [restrictToVar]
  have hStepError : ∑ j, (H j j).re = (trace H).re := by simp [trace, Complex.re_sum]
  simp_rw [h]
  rw [hStepError, hH.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

private theorem weighted_eigen_sum_ge_of_det {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    {c : ℝ} (hTraceBound4 : ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) ≤ ∑ j, (star (M j) ⬝ᵥ H *ᵥ M j).re)
    (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (hcs : 1 < c * ∏ j, s j) :
    (n : ℝ) ≤ ∑ j, s j * hH.eigenvalues j := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set M : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => ((Real.sqrt (s j) : ℝ) : ℂ)) * Uᵀ with hM
  have hAction4 : ∀ j, M j = ((Real.sqrt (s j) : ℝ) : ℂ) • ⇑(hH.eigenvectorBasis j) := fun j => by
    ext k
    simp [hM, hU, diagonal_mul]
  have hDetOne3 : ‖U.det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (det_of_mem_unitary hH.eigenvectorUnitary.2)
  have hMdet : ‖M.det‖ ^ 2 = ∏ j, s j := by
    rw [hM, det_mul, det_diagonal, det_transpose, norm_mul, hDetOne3, mul_one, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hs j).le]
  have hPointwise : ∀ j, (star (M j) ⬝ᵥ H *ᵥ M j).re = s j * hH.eigenvalues j := fun j => by
    rw [hAction4, hH.eigenvalues_eq j, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs j).le, Complex.re_ofReal_mul]
    rfl
  simpa only [hPointwise] using hTraceBound4 M (by rw [hMdet]; exact hcs)

theorem levi_eigenvalue_lower_bound : LeviFormBoundsStep := by
  intro hGrowthAux3 n f y c hc hf hTraceBound4
  obtain ⟨H, hH, hLevi⟩ := hGrowthAux3.1 n f y hf
  have hdet' : ∀ M : Matrix (Fin n) (Fin n) ℂ, 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) ≤ ∑ j, (star (M j) ⬝ᵥ H *ᵥ M j).re := by
    intro M hM
    simpa only [hLevi] using hTraceBound4 M hM
  obtain ⟨hpos, hProd14⟩ := pos_and_prod_ge_of_weighted_sum hH.eigenvalues hc
    (weighted_eigen_sum_ge_of_det hH hdet')
  have htrace : leviTrace f y = ∑ i, hH.eigenvalues i := by
    simp only [leviTrace, hLevi]
    exact sum_basis_quadratic_eq_eigen_sum hH
  set U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  have hEvalEq6 : ∀ v, leviForm2 f y v = ∑ i, hH.eigenvalues i * ‖(star U *ᵥ v) i‖ ^ 2 := fun v => by
    rw [hLevi]; exact quadratic_form_eq_eigen_sum hH v
  have hSqAux : ∀ v, normSq2 v = ∑ i, ‖(star U *ᵥ v) i‖ ^ 2 := fun v => by
    rw [← normSq_eigenvectorUnitary_mul hH v]; rfl
  refine ⟨fun v => ⟨?_, ?_⟩, fun Λ hΛ v => ?_⟩
  · rw [hEvalEq6]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hpos i).le (sq_nonneg _)
  · rw [hEvalEq6, hSqAux, htrace, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)) (sq_nonneg _)
  · rw [hEvalEq6, hSqAux, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact eigenvalue_ge_of_prod_and_sum _ hpos (hProd14 (Fin.pos i)) (htrace ▸ hΛ) i

end ArithmeticCore.Hyperbolic2
