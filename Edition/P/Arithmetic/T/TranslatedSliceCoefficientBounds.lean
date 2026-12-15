/- Reading edition
Expands translated polynomial slices, recovers their original coefficients by inverse
translation and bounds the error after removing the leading contribution at degree k − 1.
-/

module
public import P.Arithmetic.D.DirectionalTaylorCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace RayTaylorBounds
open MvPolynomial
open scoped Polynomial

theorem aeval_along_first_coordinate_line (a a' b b' x y : ℝ) (h : a' ≠ a) (F : MvPolynomial (Fin 2) ℝ) :
    aeval (rayCoordinates x y (a' / (a' - a)) (1 / (a' - a)))
        (aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F) =
      aeval ![Polynomial.X + Polynomial.C (x - a * y - b), Polynomial.C (x - a' * y - b')] F := by
  have hd : a' - a ≠ 0 := sub_ne_zero.mpr h
  have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℝ)
    (f := ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'])
    (aeval (rayCoordinates x y (a' / (a' - a)) (1 / (a' - a))))) F
  rw [AlgHom.comp_apply] at hcomp
  rw [hcomp]
  refine congrArg (fun g => aeval g F) (funext fun i => ?_)
  have h1 : Polynomial.C (a' / (a' - a)) - Polynomial.C a * Polynomial.C (1 / (a' - a)) = 1 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_1]
    congr 1
    field_simp
  have h2 : Polynomial.C (a' / (a' - a)) - Polynomial.C a' * Polynomial.C (1 / (a' - a)) = 0 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_0]
    congr 1
    field_simp
    ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_mul, aeval_X, aeval_C,
      Polynomial.algebraMap_eq, rayCoordinates, Matrix.cons_val_one]
    linear_combination h1 * Polynomial.X
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
      aeval_X, aeval_C, Polynomial.algebraMap_eq, rayCoordinates]
    linear_combination h2 * Polynomial.X

theorem coeff_translated_slice (F : MvPolynomial (Fin 2) ℝ) (s t : ℝ) (n : ℕ) :
    (aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff n =
      ∑ m ∈ F.support, F.coeff m * ((m 0).choose n * s ^ (m 0 - n) * t ^ (m 1)) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq,
    ← Polynomial.C_pow]
  rw [mul_comm ((Polynomial.X + Polynomial.C s) ^ m 0), ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  ring

def firstVariableCoeff (F : MvPolynomial (Fin 2) ℝ) (i : ℕ) : ℝ[X] :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i), Polynomial.monomial (m 1) (F.coeff m)

theorem fin_two_finsupp_ext {m m' : Fin 2 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) : m = m' :=
  Finsupp.ext fun i => by fin_cases i <;> assumption

theorem coeff_first_variable_coeff (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (firstVariableCoeff F (m 0)).coeff (m 1) = F.coeff m := by
  classical
  rw [firstVariableCoeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNonzero
    exact ite_eq_right_iff.mpr fun h1 => absurd (fin_two_finsupp_ext (Finset.mem_filter.mp hm').2 h1) hNonzero
  · intro hm
    simp only [↓reduceIte]
    exact notMem_support_iff.mp fun h => hm (Finset.mem_filter.mpr ⟨h, rfl⟩)

theorem eval_first_variable_coeff_of_shift (F : MvPolynomial (Fin 2) ℝ) (s t : ℝ) (i D : ℕ)
    (hD : ∀ m ∈ F.support, m 0 ≤ D) :
    (firstVariableCoeff F i).eval t = ∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) *
      (aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff (n + i) * (-s) ^ n := by
  set φ := aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F with hφ
  have hQ : Polynomial.taylor (-s) φ = aeval ![Polynomial.X, Polynomial.C t] F := by
    rw [Polynomial.taylor_apply, Polynomial.comp_eq_aeval, hφ]
    have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℝ)
      (f := ![Polynomial.X + Polynomial.C s, Polynomial.C t])
      (Polynomial.aeval (Polynomial.X + Polynomial.C (-s)))) F
    rw [AlgHom.comp_apply] at hcomp
    rw [hcomp]
    refine congrArg (fun g => aeval g F) (funext fun j => ?_)
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.C_neg]
      ring
    · simp
  have hcol : (firstVariableCoeff F i).eval t = (aeval ![Polynomial.X, Polynomial.C t] F).coeff i := by
    have h0 := coeff_translated_slice F 0 t i
    rw [Polynomial.C_0, add_zero] at h0
    rw [h0, firstVariableCoeff, Polynomial.eval_finsetSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_monomial]
    split_ifs with hm
    · subst hm
      simp
    · rcases Nat.lt_or_gt_of_ne hm with hm | hm
      · simp [Nat.choose_eq_zero_of_lt hm]
      · simp [zero_pow (by omega : m 0 - i ≠ 0)]
  have hPhi5 : φ.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hφ, coeff_translated_slice]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := hD m hm; omega)]
    simp
  rw [hcol, ← hQ, Polynomial.taylor_coeff,
    Polynomial.eval_eq_sum_range' (n := D + 1) ((Polynomial.natDegree_hasseDeriv_le _ _).trans_lt
      (by omega))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.hasseDeriv_coeff]

theorem lower_term_power_bound {k a b : ℕ} {s t R : ℝ} (hk : 1 ≤ k) (hR : 1 ≤ R) (hs : |s| ≤ R)
    (ht : |t| ≤ R) (ha : k - 1 ≤ a) (hab : a + b < 2 * k) (hb : a + 1 = k → b ≠ k) :
    |s| ^ (a - (k - 1)) * |t| ^ b ≤ R ^ (k - 1) * (1 + |s|) := by
  have hs0 := abs_nonneg s
  have hPos12 := abs_nonneg t
  rcases Nat.eq_or_lt_of_le ha with h | h
  · have hb' : b ≤ k - 1 := by
      have := hb (by omega)
      omega
    rw [← h, Nat.sub_self, pow_zero, one_mul]
    calc |t| ^ b ≤ R ^ b := pow_le_pow_left₀ hPos12 ht b
      _ ≤ R ^ (k - 1) := pow_le_pow_right₀ hR hb'
      _ ≤ R ^ (k - 1) * (1 + |s|) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [show a - (k - 1) = (a - k) + 1 by omega, pow_succ]
    calc |s| ^ (a - k) * |s| * |t| ^ b ≤ R ^ (a - k) * |s| * R ^ b := by gcongr
      _ = R ^ (a - k + b) * |s| := by ring
      _ ≤ R ^ (k - 1) * |s| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) hs0
      _ ≤ R ^ (k - 1) * (1 + |s|) := by gcongr; linarith

theorem translated_coeff_error_bound (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hF : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (mk : Fin 2 →₀ ℕ) (hDerived3 : mk 0 = k) (hStabSpec : mk 1 = k) (s t R : ℝ) (hR : 1 ≤ R) (hs : |s| ≤ R)
    (ht : |t| ≤ R) :
    |(aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff (k - 1) -
        k * F.coeff mk * s * t ^ k| ≤
      (∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ)) * R ^ (k - 1) * (1 + |s|) := by
  rw [coeff_translated_slice]
  have hlead : F.coeff mk * ((mk 0).choose (k - 1) * s ^ (mk 0 - (k - 1)) * t ^ (mk 1)) =
      k * F.coeff mk * s * t ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hDerived3, hStabSpec, Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.add_sub_cancel_left]
    push_cast
    ring
  have hsplit :
      ∑ m ∈ F.support, F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1)) -
        k * F.coeff mk * s * t ^ k = ∑ m ∈ F.support.erase mk,
        F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1)) := by
    rw [← hlead]
    by_cases hm : mk ∈ F.support
    · rw [Finset.sum_erase_eq_sub hm]
    · rw [Finset.erase_eq_of_notMem hm, notMem_support_iff.mp hm, zero_mul, sub_zero]
  have key : ∀ m ∈ F.support.erase mk,
      |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))| ≤
        |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) := by
    intro m hm
    obtain ⟨hNonzero, hPowLeS⟩ := Finset.mem_erase.mp hm
    obtain ⟨h1, h2⟩ := hF m hPowLeS
    rcases Nat.lt_or_ge (m 0) (k - 1) with hlt | hControl4
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    have hab : m 0 + m 1 < 2 * k :=
      h1.resolve_right fun h => hNonzero (fin_two_finsupp_ext (h.1.trans hDerived3.symm) (h.2.trans hStabSpec.symm))
    have hPointwise := lower_term_power_bound hk hR hs ht hControl4 hab fun h h' => h2 ⟨h, h'⟩
    calc |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))|
        = |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * (|s| ^ (m 0 - (k - 1)) * |t| ^ (m 1)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
          ring
      _ ≤ |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * (R ^ (k - 1) * (1 + |s|)) := by gcongr
      _ = |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) := by ring
  rw [hsplit]
  calc |∑ m ∈ F.support.erase mk,
        F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))|
      ≤ ∑ m ∈ F.support.erase mk,
        |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F.support.erase mk,
          |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) :=
        Finset.sum_le_sum key
    _ ≤ ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun m _ _ => by
          have : (0 : ℝ) ≤ R := by linarith
          positivity
    _ = _ := by simp only [Finset.sum_mul]

end RayTaylorBounds
end ArithmeticCore.Deduction2.BinaryValues2
