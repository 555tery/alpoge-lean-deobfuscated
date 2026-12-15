/- Reading edition
Bounds the increase in both polynomial degrees by 6δ³ and bounds the house norm growth of
a numerator step under explicit parameter restrictions.
-/

import P.Arithmetic.I.IteratedDifferentialNumerators
import P.Arithmetic.B.BivariatePolynomialHouseNorm

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private def CoeffDegreeLE (P : (𝓞 K)[X][X]) (d : ℕ) : Prop := ∀ i, (P.coeff i).natDegree ≤ d

omit [NumberField K] in
private lemma CoeffDegreeLE.mono {P : (𝓞 K)[X][X]} {a b : ℕ} (h : CoeffDegreeLE P a) (hab : a ≤ b) : CoeffDegreeLE P b :=
  fun i => (h i).trans hab

omit [NumberField K] in
private lemma CoeffDegreeLE.mul {P Q : (𝓞 K)[X][X]} {a b : ℕ} (hP : CoeffDegreeLE P a) (hQ : CoeffDegreeLE Q b) :
    CoeffDegreeLE (P * Q) (a + b) := fun j => by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (hP _) (hQ _))

omit [NumberField K] in
private lemma CoeffDegreeLE.sub2 {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffDegreeLE P d) (hQ : CoeffDegreeLE Q d) :
    CoeffDegreeLE (P - Q) d := fun i => by
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma CoeffDegreeLE.add {P Q : (𝓞 K)[X][X]} {d : ℕ} (hP : CoeffDegreeLE P d) (hQ : CoeffDegreeLE Q d) :
    CoeffDegreeLE (P + Q) d := fun i => by
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hP i) (hQ i))

omit [NumberField K] in
private lemma coeff_degree_le_C2 {p : (𝓞 K)[X]} {d : ℕ} (h : p.natDegree ≤ d) : CoeffDegreeLE (C p) d := fun i => by
  rw [coeff_C]
  split_ifs
  · exact h
  · simp

omit [NumberField K] in
private lemma coeff_degree_le_nat_cast (m : ℕ) : CoeffDegreeLE (m : (𝓞 K)[X][X]) 0 := by
  rw [← map_natCast C m]
  exact coeff_degree_le_C2 (natDegree_natCast m).le

omit [NumberField K] in
private lemma coeff_coeff_derivative3 (P : (𝓞 K)[X][X]) (i : ℕ) : (coeff_derivative11 P).coeff i = derivative (P.coeff i) := by
  rw [coeff_derivative11, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

omit [NumberField K] in
private lemma nat_degree_coeff_derivative_le5 (P : (𝓞 K)[X][X]) : (coeff_derivative11 P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_coeff_derivative3, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), derivative_zero]

omit [NumberField K] in
private lemma CoeffDegreeLE.coeff_derivative11 {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffDegreeLE P d) :
    CoeffDegreeLE (coeff_derivative11 P) d := fun i => by
  rw [coeff_coeff_derivative3]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h i))

omit [NumberField K] in
private lemma CoeffDegreeLE.derivative2 {P : (𝓞 K)[X][X]} {d : ℕ} (h : CoeffDegreeLE P d) :
    CoeffDegreeLE (derivative P) d := fun i => by
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← map_add, mul_comm]
  exact (natDegree_C_mul_le _ _).trans (h _)

omit [NumberField K] in
private lemma coeff_derivative_C4 (p : (𝓞 K)[X]) : coeff_derivative11 (C p) = C (derivative p) := by
  rw [coeff_derivative11, ← monomial_zero_left, sum_monomial_index _ _ (by simp)]
  simp

theorem model_differential_step_degree_bounds (M : ImportedModel K δ Λ) (e c k n : ℕ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (filterNumeratorStep M e c k A).natDegree ≤ n + 6 * δ ^ 3 ∧
      ∀ j, ((filterNumeratorStep M e c k A).coeff j).natDegree ≤ n + 6 * δ ^ 3 := by
  obtain ⟨hg, hB, hΔ, hR⟩ := M.sized
  have hDeltaDegreeBound : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (hΔ.2 0).1
  have hRDegreeBound : M.R.natDegree ≤ 2 * δ ^ 3 := by simpa using (hR.2 0).1
  have hδ : δ ≤ δ ^ 3 := by
    rcases Nat.eq_zero_or_pos δ with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) δ
  generalize δ ^ 3 = D at hg hB hΔ hR hDeltaDegreeBound hRDegreeBound hδ ⊢
  refine ⟨?_, fun j => ?_⟩
  · have t1 : (C M.Δ * coeff_derivative11 A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_C _).le ((nat_degree_coeff_derivative_le5 A).trans hA)).trans (by omega)
    have t2 : (coeff_derivative11 M.g * M.B * derivative A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le ((nat_degree_coeff_derivative_le5 M.g).trans M.degree) hB.1)
        ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA))).trans (by omega)
    have hDeltaDerivTermDegree : (((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le) hA).trans
        (by omega)
    have hDifferenceDegreeBound : (C M.Δ * coeff_derivative11 A - coeff_derivative11 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A).natDegree ≤ n + 6 * D :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le t1 t2)) hDeltaDerivTermDegree)
    unfold filterNumeratorStep
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le (natDegree_C _).le)
        hDifferenceDegreeBound).trans (by omega)
    · exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_natCast _).le
        (natDegree_C _).le) (natDegree_C _).le) hA).trans (by omega)
  · have hADegreeBound : CoeffDegreeLE A n := hA'
    have hgi : CoeffDegreeLE (coeff_derivative11 M.g) (2 * D) := CoeffDegreeLE.coeff_derivative11 fun i => (hg.2 i).1
    have hBi : CoeffDegreeLE M.B (2 * D) := fun i => (hB.2 i).1
    have hConstRDegreeBound : CoeffDegreeLE (C M.R) (2 * D) := coeff_degree_le_C2 hRDegreeBound
    have hConstDeltaDegreeBound : CoeffDegreeLE (C M.Δ) (2 * D) := coeff_degree_le_C2 hDeltaDegreeBound
    have hConstDerivRDegreeBound : CoeffDegreeLE (C (derivative M.R)) (2 * D) :=
      coeff_degree_le_C2 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hRDegreeBound))
    have hConstDerivDeltaDegreeBound : CoeffDegreeLE (C (derivative M.Δ)) (2 * D) :=
      coeff_degree_le_C2 ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hDeltaDegreeBound))
    have hX : CoeffDegreeLE (C M.Δ * coeff_derivative11 A - coeff_derivative11 M.g * M.B * derivative A -
        ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) (n + 4 * D) :=
      (((hConstDeltaDegreeBound.mul hADegreeBound.coeff_derivative11).mono (by omega)).sub2
          (((hgi.mul hBi).mul hADegreeBound.derivative2).mono (by omega))).sub2
        ((((coeff_degree_le_nat_cast _).mul hConstDerivDeltaDegreeBound).mul hADegreeBound).mono (by omega))
    have hK : CoeffDegreeLE (filterNumeratorStep M e c k A) (n + 6 * D) :=
      ((((coeff_degree_le_nat_cast e).mul hConstRDegreeBound).mul hX).mono (by omega)).add
        (((((coeff_degree_le_nat_cast c).mul hConstDerivRDegreeBound).mul hConstDeltaDegreeBound).mul hADegreeBound).mono (by omega))
    exact hK j

private lemma house_sum_nat_cast_le (m : ℕ) : houseSum (m : (𝓞 K)[X][X]) ≤ m := by
  induction m with
  | zero => simp [houseSum]
  | succ m ih =>
    have h1 : houseSum (1 : (𝓞 K)[X][X]) ≤ 1 := by simpa using house_sum_pow_le (0 : (𝓞 K)[X][X]) 0
    push_cast
    exact (house_sum_add_le _ _).trans (add_le_add ih h1)

private lemma house_sum_neg (P : (𝓞 K)[X][X]) : houseSum (-P) = houseSum P := by
  simp [houseSum, house]

private lemma house_sum_sub_le (P Q : (𝓞 K)[X][X]) : houseSum (P - Q) ≤ houseSum P + houseSum Q := by
  rw [sub_eq_add_neg, ← house_sum_neg Q]
  exact house_sum_add_le _ _

private lemma house_sum_C_derivative_le_of_sized {p : (𝓞 K)[X]} {m : ℕ} (h : Sized2 (C p) m Λ) :
    houseSum (C (derivative p)) ≤ m * ((m + 1) ^ 2 * Real.exp Λ) := by
  rw [← coeff_derivative_C4]
  exact (house_sum_coeff_derivative_le (C p) m fun i => (h.2 i).1).trans
    (mul_le_mul_of_nonneg_left (house_sum_le_of_sized h) (Nat.cast_nonneg _))

theorem house_sum_model_differential_step_le (M : ImportedModel K δ Λ) (hδ : 1 ≤ δ) (e c k n : ℕ) (he : e ≤ δ) (hc : c ≤ 2 * δ ^ 4)
    (hk : k ≤ 2 * δ ^ 5) (hn : n ≤ 14 * δ ^ 8) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    houseSum (filterNumeratorStep M e c k A) ≤ Real.exp (3 * Λ + 100 * δ) * houseSum A := by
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
  have hSizedLeQ : ∀ {P : (𝓞 K)[X][X]}, Sized2 P (2 * δ ^ 3) Λ → houseSum P ≤ Q := fun h => by
    have := house_sum_le_of_sized h
    push_cast at this
    rwa [← hd, ← hQ] at this
  have hDerivativeBound : ∀ {p : (𝓞 K)[X]}, Sized2 (C p) (2 * δ ^ 3) Λ → houseSum (C (derivative p)) ≤ 2 * d ^ 3 * Q :=
    fun h => by
      have := house_sum_C_derivative_le_of_sized h
      push_cast at this
      rwa [← hd, ← hQ] at this
  have ha := house_sum_nonneg A
  have hRSizeBound := hSizedLeQ hR
  have hDeltaSizeBound := hSizedLeQ hΔ
  have hBSizeBound := hSizedLeQ hB
  have hRDerivativeBound := hDerivativeBound hR
  have hDeltaDerivativeBound := hDerivativeBound hΔ
  have hGCoeffDerivBound : houseSum (coeff_derivative11 M.g) ≤ 2 * d ^ 3 * Q := by
    have := (house_sum_coeff_derivative_le M.g _ fun i => (hg.2 i).1).trans
      (mul_le_mul_of_nonneg_left (hSizedLeQ hg) (Nat.cast_nonneg _))
    push_cast at this
    rwa [← hd] at this
  have hACoeffDerivBound : houseSum (coeff_derivative11 A) ≤ n * houseSum A := house_sum_coeff_derivative_le A n hA'
  have hADerivativeBound : houseSum (derivative A) ≤ n * houseSum A :=
    (house_sum_derivative_le A).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) ha)
  have be : houseSum (e : (𝓞 K)[X][X]) ≤ d := (house_sum_nat_cast_le e).trans (by rw [hd]; exact_mod_cast he)
  have hCastCBound : houseSum (c : (𝓞 K)[X][X]) ≤ 2 * d ^ 4 := (house_sum_nat_cast_le c).trans (by rw [hd]; exact_mod_cast hc)
  have hCastKSuccBound : houseSum ((k + 1 : ℕ) : (𝓞 K)[X][X]) ≤ 2 * d ^ 5 + 1 :=
    (house_sum_nat_cast_le _).trans (by rw [hd]; push_cast; exact_mod_cast Nat.add_le_add_right hk 1)
  have hNBound : (n : ℝ) ≤ 14 * d ^ 8 := by rw [hd]; exact_mod_cast hn
  have hs := house_sum_nonneg (K := K)
  have step : houseSum (filterNumeratorStep M e c k A) ≤ houseSum (e : (𝓞 K)[X][X]) * houseSum (C M.R) *
      (houseSum (C M.Δ) * houseSum (coeff_derivative11 A) + houseSum (coeff_derivative11 M.g) * houseSum M.B * houseSum (derivative A) +
        houseSum ((k + 1 : ℕ) : (𝓞 K)[X][X]) * houseSum (C (derivative M.Δ)) * houseSum A) +
      houseSum (c : (𝓞 K)[X][X]) * houseSum (C (derivative M.R)) * houseSum (C M.Δ) * houseSum A := by
    unfold filterNumeratorStep
    refine (house_sum_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (house_sum_mul_le _ _).trans (mul_le_mul (house_sum_mul_le _ _) ?_ (hs _)
        (mul_nonneg (hs _) (hs _)))
      refine (house_sum_sub_le _ _).trans (add_le_add ((house_sum_sub_le _ _).trans (add_le_add
        (house_sum_mul_le _ _) ((house_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_sum_mul_le _ _)
        (hs _))))) ((house_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_sum_mul_le _ _) (hs _))))
    · exact (house_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((house_sum_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (house_sum_mul_le _ _) (hs _))) (hs _))
  have hCombinedSizeBound : houseSum (filterNumeratorStep M e c k A) ≤ (d * Q * (Q * n + 2 * d ^ 3 * Q * Q * n +
      (2 * d ^ 5 + 1) * (2 * d ^ 3 * Q)) + 2 * d ^ 4 * (2 * d ^ 3 * Q) * Q) * houseSum A := by
    have hQNonneg : 0 ≤ Q := zero_le_one.trans hOneLeQ
    have hProductBound := mul_le_mul be hRSizeBound (hs _) hDNonneg
    have hX1 := mul_le_mul hDeltaSizeBound hACoeffDerivBound (hs _) hQNonneg
    have hX2 := mul_le_mul (mul_le_mul hGCoeffDerivBound hBSizeBound (hs _) (by positivity)) hADerivativeBound (hs _) (by positivity)
    have hDeltaDerivTermBound := mul_le_mul_of_nonneg_right (mul_le_mul hCastKSuccBound hDeltaDerivativeBound (hs _) (by positivity)) ha
    have hY := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hCastCBound hRDerivativeBound (hs _)
        (by positivity)) hDeltaSizeBound (hs _)
      (by positivity)) ha
    refine step.trans (le_of_le_of_eq (add_le_add (mul_le_mul hProductBound (add_le_add (add_le_add hX1 hX2) hDeltaDerivTermBound)
      (add_nonneg (add_nonneg (mul_nonneg (hs _) (hs _)) (mul_nonneg (mul_nonneg (hs _) (hs _)) (hs _)))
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
    calc 52 * d ^ 12 * Q ^ 3 = 52 * d ^ 12 * (2 * d ^ 3 + 1) ^ 6 * Real.exp Λ ^ 3 := by rw [hQ]; ring
      _ ≤ 52 * d ^ 12 * (3 * d ^ 3) ^ 6 * Real.exp Λ ^ 3 := by gcongr
      _ = 37908 * d ^ 30 * Real.exp Λ ^ 3 := by ring
      _ ≤ Real.exp d ^ 100 * Real.exp Λ ^ 3 := by gcongr
      _ = Real.exp (3 * Λ + 100 * δ) := by rw [← hd, hE]; ring
  exact hCombinedSizeBound.trans (mul_le_mul_of_nonneg_right (key.trans hPolynomialLeExp) ha)

end ArithmeticCore.PlaneModel2
