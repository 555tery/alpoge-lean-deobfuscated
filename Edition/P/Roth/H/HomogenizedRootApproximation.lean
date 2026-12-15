/- Reading edition
Homogenizes integer polynomials into binary forms, relates their values, heights,
squarefreeness and nonvanishing, and uses Lipschitz estimates to derive root approximation
bounds from homogeneous form lower bounds.
-/

module
public import P.Roth.N.NonzeroBinaryFormNorm

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def homogenize5 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def binaryFinSuccEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem homogeneous_form_lower_bound_with_mono {d : ℕ} {β C0 C1 C0' cOneUpper : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ cOneUpper)
    (hF : HomogeneousFormValueBound d β C0 C1) : HomogeneousFormValueBound d β C0' cOneUpper := by
  intro F hOneLeF hNormSq x y hxy hLogBound28
  apply hF F hOneLeF hNormSq x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [evalBinary])
  have hL := Real.log_nonneg (one_le_padded_tensor_of_ne_zero2 hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem eval_homogenize_eq_sum (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalBinary (homogenize5 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [evalBinary, homogenize5, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem cast_eval_homogenize_eq_mul_eval_div {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((evalBinary (homogenize5 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval ((x : K) / y) := by
  rw [eval_homogenize_eq_sum, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hDivUpper : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have hYPowSplit : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hDivUpper]
  rw [hYPowSplit, div_pow]
  simp only [eq_intCast]
  field_simp

theorem homogenize_eq_sum_monomial (d : ℕ) (f : Polynomial ℤ) :
    homogenize5 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold homogenize5
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem coeff_homogenize2 (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (homogenize5 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [homogenize_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem padded_tensor_homogenize (d : ℕ) (f : Polynomial ℤ) : binaryCoeffNorm (homogenize5 d f) = integerPolynomialCoeffL1 f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (homogenize5 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, homogenize_eq_sum_monomial, coeff_sum] at hm
    obtain ⟨i, hi, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hSummandNeZero
    split_ifs at hSummandNeZero with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hSummandNeZero
  unfold binaryCoeffNorm integerPolynomialCoeffL1
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_homogenize2]

theorem homogenize_is_homogeneous6 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (homogenize5 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hDivUpper : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem map_homogenize_rat_eq_sum (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [homogenize5, map_sum]

theorem binary_fin_succ_equiv_C_mul_X_pow_mul_X_pow (a : ℚ) (i j : ℕ) :
    binaryFinSuccEquiv (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : binaryFinSuccEquiv (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : binaryFinSuccEquiv (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : binaryFinSuccEquiv (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := binaryFinSuccEquiv.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [binaryFinSuccEquiv, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem squarefree_map_homogenize_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f)) := by
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPDef⟩ : ∃ P, P = binaryFinSuccEquiv (MvPolynomial.map (Int.castRingHom ℚ) (homogenize5 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [hPDef, map_homogenize_rat_eq_sum, map_sum]
    simp only [binary_fin_succ_equiv_C_mul_X_pow_mul_X_pow]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr hfNeZero2
    exact_mod_cast this
  have hPNatDegree : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hPLeadingCoeff : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, hPNatDegree, hPc, Nat.sub_self, pow_zero, mul_one]
  have hPLeadingCoeffUnit : IsUnit P.leadingCoeff := by
    rw [hPLeadingCoeff]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hPMapOne : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hADef⟩ : ∃ A, A = binaryFinSuccEquiv a := ⟨_, rfl⟩
  have hA : P = A * A * binaryFinSuccEquiv b := by
    rw [hPDef, hb, map_mul, map_mul, hADef]
  have hALeadingCoeffUnit : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hPLeadingCoeffUnit
    exact ⟨A.leadingCoeff * (binaryFinSuccEquiv b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) * (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(binaryFinSuccEquiv b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← hPMapOne, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hIndexWeightEq : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hALeadingCoeffUnit.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← hIndexWeightEq]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hAUnit : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [hADef] at hAUnit
  simpa using hAUnit.map binaryFinSuccEquiv.symm

theorem eval_homogenize_ne_zero_of_irreducible {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    evalBinary (homogenize5 d f) x y ≠ 0 := by
  intro h0
  have hYRatNeZero : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := cast_eval_homogenize_eq_mul_eval_div (K := ℚ) hd.le x y hYRatNeZero
  rw [h0, Int.cast_zero] at h
  have hQuotientRoot : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hYRatNeZero)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hQuotientRoot
  have hIndexWeightEq : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hIndexWeightEq] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem eval_map_real_eq_sum (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem abs_root_le_coefficient_norm {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (hBasicBound : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ integerPolynomialCoeffL1 f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ integerPolynomialCoeffL1 f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [eval_map_real_eq_sum, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have hDivUpper : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ integerPolynomialCoeffL1 f := by
    unfold integerPolynomialCoeffL1
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ integerPolynomialCoeffL1 f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem abs_pow_sub_pow_le_mul_abs_sub {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hWitness : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := abs_pow_sub_pow_le_mul_abs_sub hR hu hWitness i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have hAbsVPowLe : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hWitness i
    have hPowAbsDiffNonneg : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right hPowAbsDiffNonneg hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hAbsVPowLe (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem abs_eval_sub_eval_le_mul_abs_sub {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (hWitness : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * integerPolynomialCoeffL1 f * R ^ d * |u - v| := by
  rw [eval_map_real_eq_sum, eval_map_real_eq_sum, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hDivUpper : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := abs_pow_sub_pow_le_mul_abs_sub hR hu hWitness i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hDivUpper) (pow_le_pow_right₀ hR hDivUpper)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * integerPolynomialCoeffL1 f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold integerPolynomialCoeffL1
        ring

theorem root_bound_with_of_homogeneous_bound_with {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (hBetaLe10 : β ≤ d - Real.sqrt (2 * d)) (hCZeroNonneg2 : 0 ≤ C0) (hCOneNonneg3 : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : HomogeneousFormValueBound d β C0 C1) :
    DysonApproximationBound d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy hLogBound28
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : evalBinary (homogenize5 d f) x y ≠ 0 := eval_homogenize_ne_zero_of_irreducible hfd (by omega) hirr x y hy.ne'
  have hLc : binaryCoeffNorm (homogenize5 d f) = integerPolynomialCoeffL1 f := padded_tensor_homogenize d f
  have hOneLeCoeffNorm : 1 ≤ integerPolynomialCoeffL1 f := by
    rw [← hLc]
    apply one_le_padded_tensor_of_ne_zero2
    intro h
    apply hF0
    rw [h]
    simp [evalBinary]
  have hLogCoeffNormNonneg : 0 ≤ Real.log (integerPolynomialCoeffL1 f) := Real.log_nonneg hOneLeCoeffNorm
  have hANonneg : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have hLogYLower : 4 + A + B * Real.log (integerPolynomialCoeffL1 f) ≤ Real.log y := by
    nlinarith [mul_nonneg hCOneNonneg3 hLogCoeffNormNonneg]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 hLogCoeffNormNonneg]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have hEvalZero : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have hAbsAlphaLeCoeffNorm : |α| ≤ integerPolynomialCoeffL1 f := abs_root_le_coefficient_norm hfd (by omega) hfNeZero2 hOneLeCoeffNorm hEvalZero
  have hrR : |(x : ℝ) / y| ≤ integerPolynomialCoeffL1 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := abs_eval_sub_eval_le_mul_abs_sub hfd (by linarith : (1 : ℝ) ≤ integerPolynomialCoeffL1 f + 1) hrR (by linarith : |α| ≤ integerPolynomialCoeffL1 f + 1)
  rw [hEvalZero, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hWitness := cast_eval_homogenize_eq_mul_eval_div (K := ℝ) hfd.le x y hY.ne'
  have hAbsFormEvalLe : |((evalBinary (homogenize5 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d * |α - x / y|) := by
    rw [hWitness, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have hLogMaxLower : C0 + C1 * Real.log (binaryCoeffNorm (homogenize5 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 hLogCoeffNormNonneg]
  have hFormEstimate := hF (homogenize5 d f) (homogenize_is_homogeneous6 hfd.le)
    (squarefree_map_homogenize_of_irreducible hfd hirr) x y hF0 hLogMaxLower
  have hYPowLower : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have hCoeffNormPos : 0 < integerPolynomialCoeffL1 f := by linarith
  have hPos2 : 0 < integerPolynomialCoeffL1 f + 1 := by linarith
  have hKPos : 0 < (d : ℝ) * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d := mul_pos (mul_pos hdPos hCoeffNormPos) (pow_pos hPos2 d)
  have hLogDLeSubOne : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hdPos
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hLogNormSuccLe : Real.log (integerPolynomialCoeffL1 f + 1) ≤ 1 + Real.log (integerPolynomialCoeffL1 f) := by
    have h2 : integerPolynomialCoeffL1 f + 1 ≤ 2 * integerPolynomialCoeffL1 f := by linarith
    have := Real.log_le_log hPos2 h2
    rw [Real.log_mul two_ne_zero hCoeffNormPos.ne'] at this
    linarith
  have hLogBound7 : Real.log ((d : ℝ) * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log (integerPolynomialCoeffL1 f) := by
    rw [Real.log_mul (mul_pos hdPos hCoeffNormPos).ne' (pow_ne_zero _ hPos2.ne'),
      Real.log_mul hdPos.ne' hCoeffNormPos.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hLogNormSuccLe hdPos.le]
  have hLeBetaLogY : 2 * d - 1 + (d + 1) * Real.log (integerPolynomialCoeffL1 f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left hLogYLower hβ.le, mul_nonneg (sub_nonneg.mpr hB) hLogCoeffNormNonneg,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) hLogCoeffNormNonneg]
  have key : (d : ℝ) * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff hKPos (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have hYPowProductEq : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [hYPowProductEq]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := hYPowLower
      _ < |((evalBinary (homogenize5 d f) x y : ℤ) : ℝ)| := hFormEstimate
      _ ≤ (y : ℝ) ^ d * (d * integerPolynomialCoeffL1 f * (integerPolynomialCoeffL1 f + 1) ^ d * |α - x / y|) := hAbsFormEvalLe
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _)) (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem homogeneous_implies_root : HomogeneousBoundImpliesDyson := by
  intro hR d hd β hβ hBetaLe10
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ hBetaLe10
  have hBetaNeZero : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact root_bound_with_of_homogeneous_bound_with hd hβ hBetaLe10 (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (homogeneous_form_lower_bound_with_mono (le_max_left _ _) (le_max_left _ _) hF)

end ArithmeticCore.Roth2
