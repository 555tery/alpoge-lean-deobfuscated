/- Reading edition
Combines integer height estimates, weighted degree bounds, coordinate axis divisibility
and prime selection hypotheses to establish a lower bound for nonzero weighted form
values.
-/

module
public import P.Roth.P.ParameterReductionStepsMirror
public import P.Roth.N.NonzeroBinaryFormNorm

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace Liouville

theorem integer_log_height_mul_le4 (u v : ℤ) : integerLogHeight (u * v) ≤ integerLogHeight u + integerLogHeight v := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem integer_log_height_eq_log_abs_of_ne_zero4 {c : ℤ} (h : c ≠ 0) : integerLogHeight c = Real.log |(c : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem integer_log_height_eq_zero_of_abs_le_one3 {c : ℤ} (h : |c| ≤ 1) : integerLogHeight c = 0 := by
  unfold integerLogHeight
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem integer_log_height_le_log_of_abs_le3 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R) (h : |(c : ℝ)| ≤ R) : integerLogHeight c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem integer_log_height_le_of_abs_le_pow2 {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    integerLogHeight c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact integer_log_height_le_log_of_abs_le3 (one_le_pow₀ hX) h

theorem padded_tensor_nonneg4 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ binaryCoeffNorm Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_padded_tensor (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ binaryCoeffNorm Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact padded_tensor_nonneg4 Φ

theorem abs_coeff_rename_le_padded_tensor (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ binaryCoeffNorm Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact abs_coeff_le_padded_tensor Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero, abs_zero]
    exact padded_tensor_nonneg4 Φ

theorem coeff_rename_last_single_eq_zero (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem abs_graph_relation_coeff_le_padded_tensor (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ binaryCoeffNorm Φ) (d : Fin 3 →₀ ℕ) (j : Unit) :
    |((graphRelationPoly Φ j).coeff d : ℝ)| ≤ binaryCoeffNorm Φ := by
  simp only [graphRelationPoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [coeff_rename_last_single_eq_zero, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact abs_coeff_rename_le_padded_tensor Φ d

theorem weighted_exponent_sum_of_coeff_ne_zero {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem total_degree_le_of_weighted_homogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := weighted_exponent_sum_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem graph_relation_total_degree_le {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) : (graphRelationPoly Φ j).totalDegree ≤ δ := by
  unfold graphRelationPoly
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (total_degree_le_of_weighted_homogeneous ha hb h)

theorem exists_pow_dvd_eval_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : evalBinary Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ evalBinary Φ 0 y := by
  have he : evalBinary Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [evalBinary, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hDZeroEqZero : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at hNonzero
    exact hNonzero rfl
  have hw := weighted_exponent_sum_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [hDZeroEqZero, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_exponent_sum_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem exists_pow_dvd_eval_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : evalBinary Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ evalBinary Φ x 0 := by
  have he : evalBinary Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [evalBinary, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hDOneEqZero : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at hNonzero
    exact hNonzero rfl
  have hw := weighted_exponent_sum_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [hDOneEqZero, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weighted_exponent_sum_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem normalized_shifted_X_nonneg2 (a b : ℕ) (x y : ℤ) : 0 ≤ weightedPairHeight a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_x_le_normalized_shifted_X_pow {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ weightedPairHeight a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ weightedPairHeight a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem abs_y_le_normalized_shifted_X_pow (a : ℕ) {b : ℕ} (hb : 0 < b) (x y : ℤ) : |(y : ℝ)| ≤ weightedPairHeight a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ weightedPairHeight a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem normalized_pow_le_abs_eval_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : evalBinary Φ 0 y ≠ 0) :
    weightedPairHeight a b 0 y ^ (δ : ℝ) ≤ |(evalBinary Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := exists_pow_dvd_eval_zero_left hb h y hm
  have hX : weightedPairHeight a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold weightedPairHeight
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |evalBinary Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hRatioEq7 : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hRatioEq7, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|evalBinary Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem normalized_pow_le_abs_eval_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : evalBinary Φ x 0 ≠ 0) :
    weightedPairHeight a b x 0 ^ (δ : ℝ) ≤ |(evalBinary Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := exists_pow_dvd_eval_zero_right ha h x hm
  have hX : weightedPairHeight a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold weightedPairHeight
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |evalBinary Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hRatioEq7 : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hRatioEq7, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|evalBinary Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem false_of_eval_le_of_parameters {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hPowLe : a + b < δ)
    (hDeltaLe10 : δ ≤ k) (hKLe10 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (hDeltaMuLe : (δ : ℝ) * μ ≤ a * K + e)
    (hExpLe13 : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (sqrtDegreeSum a b δ + β))
    (hN : AuxiliaryConstructionExists a b δ k K e μ) (hC : PrimeSelectionBound (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Data2 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : evalBinary Φ x y ≠ 0) (hLBound2 : 1 ≤ binaryCoeffNorm Φ) (hJLe8 : (J₀ : ℝ) + 1 ≤ Real.log (weightedPairHeight a b x y))
    (hQ : (Q : ℝ) * Real.log (binaryCoeffNorm Φ) ≤ Real.log (weightedPairHeight a b x y))
    (hLogLe23 : 1 + Real.log (binaryCoeffNorm Φ) ≤ Real.log (weightedPairHeight a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (hWitness : |((![x, y] i : ℤ) : ℝ)| = weightedPairHeight a b x y ^ (wt a b i))
    (hSmall17 : |(evalBinary Φ x y : ℝ)| ≤ weightedPairHeight a b x y ^ ((δ : ℝ) - sqrtDegreeSum a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, hXDef⟩ : ∃ X, X = weightedPairHeight a b x y := ⟨_, rfl⟩
  have hAbsXLePow : |(x : ℝ)| ≤ X ^ a := hXDef ▸ abs_x_le_normalized_shifted_X_pow b ha x y
  have hAbsYLePow : |(y : ℝ)| ≤ X ^ b := hXDef ▸ abs_y_le_normalized_shifted_X_pow a hb x y
  have hXNonneg : 0 ≤ X := hXDef ▸ normalized_shifted_X_nonneg2 a b x y
  rw [← hXDef] at hJLe8 hQ hLogLe23 hWitness hSmall17
  obtain ⟨logX, hLogXEq⟩ : ∃ logX, logX = Real.log X := ⟨_, rfl⟩
  rw [← hLogXEq] at hJLe8 hQ hLogLe23
  have hJZeroNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hOneLeLogX : 1 ≤ logX := by linarith
  have hLogXNonneg : 0 ≤ logX := by linarith
  have hXPos3 : 0 < X := by
    rcases hXNonneg.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hLogXEq
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hXPos3.le hc.le
    linarith
  have hLogHeightNonneg : 0 ≤ Real.log (binaryCoeffNorm Φ) := Real.log_nonneg hLBound2
  have hHeightXLe : integerLogHeight x ≤ a * logX := hLogXEq ▸ integer_log_height_le_of_abs_le_pow2 hX1 hAbsXLePow
  have hHeightYLe : integerLogHeight y ≤ b * logX := hLogXEq ▸ integer_log_height_le_of_abs_le_pow2 hX1 hAbsYLePow
  have hAbsEvalPos : 0 < |(evalBinary Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have hSqrtNonneg6 : 0 ≤ sqrtDegreeSum a b δ := Real.sqrt_nonneg _
  have hAbsEvalLePow : |(evalBinary Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact hSmall17.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hHeightAux3 : integerLogHeight (evalBinary Φ x y) ≤ δ * logX := hLogXEq ▸ integer_log_height_le_of_abs_le_pow2 hX1 hAbsEvalLePow
  have hLogM : integerLogHeight (evalBinary Φ x y) ≤ ((δ : ℝ) - sqrtDegreeSum a b δ - β) * logX := by
    rw [integer_log_height_eq_log_abs_of_ne_zero4 hm, hLogXEq, ← Real.log_rpow hXPos3]
    exact Real.log_le_log hAbsEvalPos hSmall17
  obtain ⟨B, hBEq⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hBEq] at hExpLe13
  have hDeltaLeB : (δ : ℝ) ≤ B := by rw [hBEq]; exact_mod_cast le_max_left δ b
  have hbLeB : (b : ℝ) ≤ B := by rw [hBEq]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hThreeLeDelta : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 4 * B * logX := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hJPos : 0 < J := by rw [hJEq]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have hJNeZero : J ≠ 0 := hJPos.ne'
  have hThreeXLocLeJ : 3 * logX ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) hLogXNonneg
    rw [hJEq]
    linarith
  obtain ⟨s, hsEq⟩ : ∃ s : ℝ, s = logX / J := ⟨_, rfl⟩
  obtain ⟨τ, hDiffAt⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => integerLogHeight (binaryEvalTriple Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, hGammaEq⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have hsMulJ : s * J = logX := by rw [hsEq, div_mul_cancel₀ _ hJNeZero]
  have hTauEstimate2 : ∀ l, τ l * J = integerLogHeight (binaryEvalTriple Φ x y l) := fun l => by rw [hDiffAt, div_mul_cancel₀ _ hJNeZero]
  have hzZero : binaryEvalTriple Φ x y 0 = x := rfl
  have hzOne : binaryEvalTriple Φ x y 1 = y := rfl
  have hz2 : binaryEvalTriple Φ x y 2 = evalBinary Φ x y := rfl
  have hzb : ∀ l, integerLogHeight (binaryEvalTriple Φ x y l) ≤ B * logX := by
    intro l
    fin_cases l
    · exact hHeightXLe.trans (mul_le_mul_of_nonneg_right (hab'.trans hbLeB) hLogXNonneg)
    · exact hHeightYLe.trans (mul_le_mul_of_nonneg_right hbLeB hLogXNonneg)
    · exact hHeightAux3.trans (mul_le_mul_of_nonneg_right hDeltaLeB hLogXNonneg)
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    rw [hDiffAt]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le
  obtain ⟨D, hD0, hDProp, hND⟩ := hN Φ hΦ
  have hCoordNeZero : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, hSigmaMulEqAbs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne hCoordNeZero with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : binaryEvalTriple Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have hEvalJoint : ∀ j f, eval (binaryEvalTriple Φ x y) (hJoint4 i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [hJoint4, eval_mul, eval_C, eval_X]
    rw [hzi, hSigmaMulEqAbs]
  have hWeightedHeight : integerLogHeight |(![x, y] i : ℤ)| = (wt a b i : ℝ) * logX := by
    rw [integer_log_height_eq_log_abs_of_ne_zero4 (abs_ne_zero.2 hCoordNeZero), Int.cast_abs, abs_abs, hWitness, Real.log_pow, hLogXEq]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B := (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans hbLeB
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hGammaNonneg : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [hsEq]; exact div_nonneg hLogXNonneg hJPos.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (hTauNonneg 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) + (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [hGammaEq, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hGammaAddInvLe : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * logX / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = logX * ((wt a b i : ℝ) * K + e) - (logX * δ - integerLogHeight (evalBinary Φ x y)) * μ + J / k := by
      have h := hTauEstimate2 2
      rw [hz2] at h
      rw [hGammaEq, ← hsMulJ, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * logX / J)) * J = K * (wt a b i : ℝ) * logX := by
      rw [mul_assoc, div_mul_cancel₀ _ hJNeZero]
      ring
    have g1 : logX * (e + 4 * B / k) ≤ logX * (μ * (sqrtDegreeSum a b δ + β)) := mul_le_mul_of_nonneg_left hExpLe13 hLogXNonneg
    have g2 : integerLogHeight (evalBinary Φ x y) * μ ≤ ((δ : ℝ) - sqrtDegreeSum a b δ - β) * logX * μ :=
        mul_le_mul_of_nonneg_right hLogM hμ.le
    have hJDivK : J / k = logX * (4 * B / k) := by rw [hJEq]; ring
    refine le_of_mul_le_mul_right ?_ hJPos
    rw [e1, e2, hJDivK]
    linarith
  have hProdNeZero : x * y * evalBinary Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have hBaseEq : integerLogHeight (x * y * evalBinary Φ x y * D) ≤ k * J := by
    have h1 := integer_log_height_mul_le4 (x * y * evalBinary Φ x y) D
    have h2 := integer_log_height_mul_le4 (x * y) (evalBinary Φ x y)
    have h3 := integer_log_height_mul_le4 x y
    have h4 : (k : ℝ) * (1 + Real.log (binaryCoeffNorm Φ)) ≤ k * logX := mul_le_mul_of_nonneg_left hLogLe23 hKPos.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have hSumMulXLocLe : ((a : ℝ) + b + δ) * logX ≤ 2 * k * logX := mul_le_mul_of_nonneg_right h5 hLogXNonneg
    have h7 : (k : ℝ) * (3 * logX) ≤ k * J := mul_le_mul_of_nonneg_left hThreeXLocLeJ hKPos.le
    linarith
  obtain ⟨p, hp, hpM, hkp, hF⟩ := hC J (binaryEvalTriple Φ x y) (graphRelationPoly Φ) (hJoint4 i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * evalBinary Φ x y * D) (by linarith)
    (fun l => ⟨(hTauEstimate2 l).ge, by
      rw [hDiffAt]
      rw [div_le_iff₀ hJPos]
      have := hzb l
      rw [hJEq]
      linarith⟩)
    (fun j => ⟨⟨(graph_relation_total_degree_le ha hb (by omega) hΦ.iso j).trans hDeltaLe10, fun d => by
      have h1 := integer_log_height_le_log_of_abs_le3 hLBound2 (abs_graph_relation_coeff_le_padded_tensor Φ hLBound2 d j)
      have h2 : (Q : ℝ) * integerLogHeight ((graphRelationPoly Φ j).coeff d) ≤ Q * Real.log (binaryCoeffNorm Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [graphRelationPoly, map_sub, eval_X, eval_rename]
      have hCastSuccEq : (binaryEvalTriple Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [hCastSuccEq]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [hJoint4]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(hJoint4 i σ j f).coeff d| ≤ 1 := by
          simp only [hJoint4, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [integer_log_height_eq_zero_of_abs_le_one3 h, mul_zero]
        exact hJPos.le⟩, hKLe10, by
        rw [hEvalJoint]
        exact abs_pos.2 hCoordNeZero, by
        rw [hEvalJoint, hWeightedHeight, hJEq]
        have := mul_le_mul_of_nonneg_right hwB hLogXNonneg
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, hGammaNonneg, by
        rw [Fintype.sum_unique, hEvalJoint, hWeightedHeight]
        exact hGammaAddInvLe⟩)
    hProdNeZero hBaseEq
  have hs0 : 0 ≤ s := by rw [hsEq]; exact div_nonneg hLogXNonneg hJPos.le
  have heSmall : ∀ l, ∀ c : ℕ, integerLogHeight (binaryEvalTriple Φ x y l) ≤ c * logX → τ l ≤ c * s := fun l c h => by
    rw [hDiffAt, hsEq, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hJPos).2 h
  obtain ⟨F, hFAux2, hDenNeZero⟩ := hND i σ x y hσ hx hy hm p hp hkp hpM s τ hs0 (hTauNonneg 0) (heSmall 0 a hHeightXLe) (hTauNonneg 1)
    (heSmall 1 b hHeightYLe) (hTauNonneg 2) (heSmall 2 δ hHeightAux3)
  rw [← hGammaEq] at hFAux2
  exact hDenNeZero (hF F hFAux2)

end Liouville

open Liouville in
theorem parameters_imply_lower_bound : AuxiliaryConstructionImpliesWeightedBound := by
  intro a b δ n k K J₀ Q e μ ha hab hPowLe hG hN hC Φ hΦ x y hm hX
  obtain ⟨hGParam, hDeltaLe10, hKLe10, hμ, hDeltaMuLe, hExpLe13⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hPhiNeZero : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [evalBinary])
  have hLBound2 : 1 ≤ binaryCoeffNorm Φ := one_le_padded_tensor_of_ne_zero2 hPhiNeZero
  have hLogHeightNonneg : 0 ≤ Real.log (binaryCoeffNorm Φ) := Real.log_nonneg hLBound2
  have hQMulLogNonneg : (0 : ℝ) ≤ Q * Real.log (binaryCoeffNorm Φ) := mul_nonneg (Nat.cast_nonneg _) hLogHeightNonneg
  have hJZeroNonneg2 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have hJLe8 : (J₀ : ℝ) + 1 ≤ Real.log (weightedPairHeight a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (binaryCoeffNorm Φ) ≤ Real.log (weightedPairHeight a b x y) := by linarith
  have hLogLe23 : 1 + Real.log (binaryCoeffNorm Φ) ≤ Real.log (weightedPairHeight a b x y) := by linarith
  have hOneLeLogHeight : 1 ≤ Real.log (weightedPairHeight a b x y) := by linarith
  have hXPos3 : 0 < weightedPairHeight a b x y := by
    rcases (normalized_shifted_X_nonneg2 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hOneLeLogHeight
      linarith
  have hX1 : 1 < weightedPairHeight a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hXPos3.le hc
    linarith
  have hSqrtNonneg6 : 0 ≤ sqrtDegreeSum a b δ := Real.sqrt_nonneg _
  have hlt : weightedPairHeight a b x y ^ ((δ : ℝ) - sqrtDegreeSum a b δ - 1 / ((n : ℝ) + 1)) < weightedPairHeight a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (normalized_pow_le_abs_eval_zero_left ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (normalized_pow_le_abs_eval_zero_right ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have hHeightEqXPow : weightedPairHeight a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine false_of_eval_le_of_parameters ha hab hPowLe hDeltaLe10 hKLe10 hμ hβ hDeltaMuLe hExpLe13 hN hC hΦ
        hx0 hy0 hm hLBound2 hJLe8 hQ hLogLe23 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = weightedPairHeight a b x y ^ a
    rw [hHeightEqXPow, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have hHeightEqYPow : weightedPairHeight a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine false_of_eval_le_of_parameters ha hab hPowLe hDeltaLe10 hKLe10 hμ hβ hDeltaMuLe hExpLe13 hN hC hΦ
        hx0 hy0 hm hLBound2 hJLe8 hQ hLogLe23 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = weightedPairHeight a b x y ^ b
    rw [hHeightEqYPow, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end ArithmeticCore.Roth2
