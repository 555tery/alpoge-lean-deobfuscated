/- Reading edition
Bounds both polynomial degrees and the sum of coefficient houses after one differential
numerator step using the size restrictions on the function field model.
-/

import P.ExplicitBounds.I.IteratedModelDifferentialOperators
import P.ExplicitBounds.B.BivariateHouseNorm

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def coeffDegreeAtMost (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma coeffDegreeAtMost.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : coeffDegreeAtMost P a) (hab : a ≤ b) :
    coeffDegreeAtMost P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma coeffDegreeAtMost.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : coeffDegreeAtMost P a) (hQ : coeffDegreeAtMost Q b) :
    coeffDegreeAtMost (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma coeffDegreeAtMost.sub2 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : coeffDegreeAtMost P d) (hQ : coeffDegreeAtMost Q d) :
    coeffDegreeAtMost (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeffDegreeAtMost.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : coeffDegreeAtMost P d) (hQ : coeffDegreeAtMost Q d) :
    coeffDegreeAtMost (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeff_degree_at_most_C {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : coeffDegreeAtMost (C p) d :=
    fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma coeff_degree_at_most_nat_cast (m : ℕ) : coeffDegreeAtMost (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeff_degree_at_most_C (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_derivative_coeffs (P : (𝓞 K)[X][X]) (i : ℕ) : (coeffDerivative2 P).coeff i =
    derivative (P.coeff i) := by
  rw [coeffDerivative2, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma nat_degree_derivative_coeffs_le (P : (𝓞 K)[X][X]) : (coeffDerivative2 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_derivative_coeffs, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma coeffDegreeAtMost.coeffDerivative2 {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeffDegreeAtMost P d) :
    coeffDegreeAtMost (coeffDerivative2 P) d :=
    fun i => by
  rw [coeff_derivative_coeffs]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma coeffDegreeAtMost.derivative2 {P : (𝓞 K)[X][X]} {d : ℕ} (h : coeffDegreeAtMost P d) :
    coeffDegreeAtMost (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma derivative_coeffs_C (p : (𝓞 K)[X]) : coeffDerivative2 (C p) = C (derivative p) := by
  rw [coeffDerivative2, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem numerator_step_degree_bounds (M : BoundedMonicModel K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X])
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (modelDifferentialStep M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((modelDifferentialStep M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hDeltaDegreeBound : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hRDegreeBound : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR hDeltaDegreeBound hRDegreeBound hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * coeffDerivative2 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((nat_degree_derivative_coeffs_le A).trans hA)).trans
          (by omega)
    have t2 : (coeffDerivative2 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          ((nat_degree_derivative_coeffs_le M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have hDeltaDerivTermDegree : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hA).trans (by omega)
    have hDifferenceDegreeBound : (C M.Δ * coeffDerivative2 A - coeffDerivative2 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) hDeltaDerivTermDegree)
    unfold modelDifferentialStep
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
          (natDegree_C _).le) hDifferenceDegreeBound).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le
          (natDegree_natCast _).le (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have hADegreeBound : coeffDegreeAtMost A n := hA'
    have hgi : coeffDegreeAtMost (coeffDerivative2 M.g) (2 * D) := coeffDegreeAtMost.coeffDerivative2 fun i => (hg.2 i).1
    have hBi : coeffDegreeAtMost M.B (2 * D) := fun i => (hB.2 i).1
    have hConstRDegreeBound : coeffDegreeAtMost (C M.R) (2 * D) := coeff_degree_at_most_C hRDegreeBound
    have hConstDeltaDegreeBound : coeffDegreeAtMost (C M.Δ) (2 * D) := coeff_degree_at_most_C hDeltaDegreeBound
    have hConstDerivRDegreeBound : coeffDegreeAtMost (C (derivative M.R)) (2 * D) :=
      coeff_degree_at_most_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hRDegreeBound))
    have hConstDerivDeltaDegreeBound : coeffDegreeAtMost (C (derivative M.Δ)) (2 * D) :=
      coeff_degree_at_most_C ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hDeltaDegreeBound))
    have hX : coeffDegreeAtMost (C M.Δ * coeffDerivative2 A - coeffDerivative2 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((hConstDeltaDegreeBound.mul hADegreeBound.coeffDerivative2).mono (by omega)).sub2
          (((hgi.mul hBi).mul hADegreeBound.derivative2).mono (by omega))).sub2
        ((((coeff_degree_at_most_nat_cast _).mul hConstDerivDeltaDegreeBound).mul hADegreeBound).mono (by omega))
    have hK : coeffDegreeAtMost (modelDifferentialStep M e c k A) (n + 6 * D) :=
      ((((coeff_degree_at_most_nat_cast e).mul hConstRDegreeBound).mul hX).mono (by omega)).add
        (((((coeff_degree_at_most_nat_cast c).mul hConstDerivRDegreeBound).mul hConstDeltaDegreeBound).mul hADegreeBound).mono (by omega))
    exact hK j

private lemma house_sum_nat_cast_le (m : ℕ) : bivariateHouseNorm (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [bivariateHouseNorm]
  | succ m ih =>
    have h1 : bivariateHouseNorm (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using bivariate_house_norm_pow_le (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (bivariate_house_norm_add_le _ _).trans (add_le_add ih h1)

private lemma house_sum_neg (P : (𝓞 K)[X][X]) : bivariateHouseNorm (-P) = bivariateHouseNorm P := by
  simp [bivariateHouseNorm, house]

private lemma house_sum_sub_le (P Q : (𝓞 K)[X][X]) : bivariateHouseNorm (P - Q) ≤ bivariateHouseNorm P + bivariateHouseNorm Q := by
  rw [sub_eq_add_neg, ← house_sum_neg Q]
  exact bivariate_house_norm_add_le _ _

private lemma house_sum_C_derivative_le {p : (𝓞 K)[X]} {m : ℕ} (h : HasBivariateSizeBound (C p) m Λ) :
    bivariateHouseNorm (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← derivative_coeffs_C]
  exact (house_norm_coeff_derivative_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (bivariate_house_norm_le_of_sized h) (Nat.cast_nonneg _))

theorem numerator_step_house_sum_le (M : BoundedMonicModel K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ)
    (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    bivariateHouseNorm (modelDifferentialStep M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * bivariateHouseNorm A := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (le_max_left _ _)).trans ((hR.2 0).2 0)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δ := ⟨_, rfl⟩
  have hOneLeD : 1 ≤ d := by rw [hd]; exact_mod_cast hδ
  have hDNonneg : 0 ≤ d := zero_le_one.trans hOneLeD
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * d ^ 3 + 1) ^ 2 * Real.exp Λ := ⟨_, rfl⟩
  have hOneLeQ : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) hOneLeD]))
      (Real.one_le_exp hΛ)
  have hSizedLeQ : ∀ {P : (𝓞 K)[X][X]}, HasBivariateSizeBound P (2 * δ ^ 3) Λ → bivariateHouseNorm P ≤ Q := fun h => by
    have := bivariate_house_norm_le_of_sized h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have hConstDerivativeBound : ∀ {p : (𝓞 K)[X]}, HasBivariateSizeBound (C p) (2 * δ ^ 3) Λ → bivariateHouseNorm (C (derivative p)) ≤
      2 * d ^ 3 * Q :=
    fun h => by
      have := house_sum_C_derivative_le h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := bivariate_house_norm_nonneg A
  have hRSizeBound := hSizedLeQ hR
  have hDeltaSizeBound := hSizedLeQ hΔ
  have hBSizeBound := hSizedLeQ hB
  have hRDerivativeBound := hConstDerivativeBound hR
  have hDeltaDerivativeBound := hConstDerivativeBound hΔ
  have hGCoeffDerivBound : bivariateHouseNorm (coeffDerivative2 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (house_norm_coeff_derivative_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (hSizedLeQ hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have hACoeffDerivBound : bivariateHouseNorm (coeffDerivative2 A) ≤ n * bivariateHouseNorm A := house_norm_coeff_derivative_le A n hA'
  have hADerivativeBound : bivariateHouseNorm (derivative A) ≤ n * bivariateHouseNorm A :=
    (bivariate_house_norm_derivative_le A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : bivariateHouseNorm (e : (𝓞 K)[X][X]) ≤ d :=
    (house_sum_nat_cast_le e).trans (by rw [hd]; exact_mod_cast he)
  have hCastCBound : bivariateHouseNorm (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 :=
    (house_sum_nat_cast_le c).trans (by rw [hd]; exact_mod_cast hc)
  have hCastKSuccBound : bivariateHouseNorm ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (house_sum_nat_cast_le _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have hNBound : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := bivariate_house_norm_nonneg (K := K)
  have step : bivariateHouseNorm (modelDifferentialStep M e c k A) ≤ bivariateHouseNorm (e : (𝓞 K)[X][X]) * bivariateHouseNorm (C M.R) *
      (bivariateHouseNorm (C M.Δ) * bivariateHouseNorm (coeffDerivative2 A) + bivariateHouseNorm (coeffDerivative2 M.g) *
          bivariateHouseNorm M.B * bivariateHouseNorm
          (derivative A) +
        bivariateHouseNorm ((k + 1 : ℕ) : (𝓞 K)[X][X]) * bivariateHouseNorm (C (derivative M.Δ)) * bivariateHouseNorm A) +
      bivariateHouseNorm (c : (𝓞 K)[X][X]) * bivariateHouseNorm (C (derivative M.R)) * bivariateHouseNorm
          (C M.Δ) * bivariateHouseNorm A := by
    unfold modelDifferentialStep
    refine (bivariate_house_norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (bivariate_house_norm_mul_le _ _).trans (mul_le_mul (bivariate_house_norm_mul_le _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (house_sum_sub_le _ _).trans (add_le_add ((house_sum_sub_le _ _).trans (add_le_add
        (bivariate_house_norm_mul_le _ _) ((bivariate_house_norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (bivariate_house_norm_mul_le _ _)
        (hs _))))) ((bivariate_house_norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (bivariate_house_norm_mul_le _ _) (hs _))))
    · exact (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((bivariate_house_norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (bivariate_house_norm_mul_le _ _) (hs _))) (hs _))
  have hCombinedSizeBound : bivariateHouseNorm (modelDifferentialStep M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * bivariateHouseNorm A := by
    have hQNonneg : 0 ≤ Q := zero_le_one.trans hOneLeQ
    have hProductBound := mul_le_mul be hRSizeBound (hs _) hDNonneg
    have hX1 := mul_le_mul hDeltaSizeBound hACoeffDerivBound (hs _) hQNonneg
    have hX2 := mul_le_mul (mul_le_mul hGCoeffDerivBound hBSizeBound (hs _) (by positivity)) hADerivativeBound (hs _) (by positivity)
    have hDeltaDerivTermBound := mul_le_mul_of_nonneg_right (mul_le_mul hCastKSuccBound hDeltaDerivativeBound (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul hCastCBound hRDerivativeBound (hs _) (by positivity)) hDeltaSizeBound (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add
        (mul_le_mul hProductBound (add_le_add (add_le_add hX1 hX2) hDeltaDerivTermBound)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _))
          (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
        (mul_nonneg (mul_nonneg (hs _) (hs _)) ha)) (by positivity)) hY) (by ring))
  have key : d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n + (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) +
      2 * d ^ 4 * (2 * d ^ 3 * Q) * Q ≤ 52 * d ^ 12 * Q ^ 3 := by
    have hQNonneg : 0 ≤ Q := zero_le_one.trans hOneLeQ
    have f1 : d ^ 9 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hOneLeD (by norm_num))
      (pow_le_pow_right₀ hOneLeQ (by norm_num)) (by positivity) (by positivity)
    have f2 : d ^ 4 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hOneLeD (by norm_num))
      (pow_le_pow_right₀ hOneLeQ (by norm_num)) (by positivity) (by positivity)
    have hPowProductLe : d ^ 7 * Q ^ 2 ≤ d ^ 12 * Q ^ 3 := mul_le_mul (pow_le_pow_right₀ hOneLeD (by norm_num))
      (pow_le_pow_right₀ hOneLeQ (by norm_num)) (by positivity) (by positivity)
    have hScaledByDQSqr := mul_le_mul_of_nonneg_left hNBound (by positivity : (0 : ℝ) ≤ d * Q ^ 2)
    have hScaledByDFourQCube := mul_le_mul_of_nonneg_left hNBound (by positivity : (0 : ℝ) ≤ d ^ 4 * Q ^ 3)
    nlinarith [f1, f2, hPowProductLe, hScaledByDQSqr, hScaledByDFourQCube]
  have hPolynomialLeExp : 52 * d ^ 12 * Q ^ 3 ≤ Real.exp (3 * Λ + 100 * δ) := by
    have h3 : 2 * d ^ 3 + 1 ≤ 3 * d ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hOneLeD]
    have hE : Real.exp (3 * Λ + 100 * d) = Real.exp Λ ^ 3 * Real.exp d ^ 100 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    have hDAddOneLeExp : d + 1 ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have hPolyLeExp : 37908 * d ^ 30 ≤ Real.exp d ^ 100 := by
      calc 37908 * d ^ 30 ≤ 2 ^ 70 * d ^ 30 := by gcongr; norm_num
        _ ≤ (d + 1) ^ 70 * (d + 1) ^ 30 := by gcongr <;> linarith
        _ = (d + 1) ^ 100 := by ring
        _ ≤ Real.exp d ^ 100 := by gcongr
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by
          rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact hCombinedSizeBound.trans (mul_le_mul_of_nonneg_right (key.trans hPolynomialLeExp) ha)

end ArithBounds.FunctionFieldReduction
