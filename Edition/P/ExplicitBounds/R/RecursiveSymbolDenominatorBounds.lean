/- Reading edition
Develops bounds for clearing denominators in rational polynomial coefficients and
propagates them through normalized derivatives, matrix powers and characteristic
polynomials in a recursive symbol construction.
-/

import P.ExplicitBounds.R.RootInvariantListStatements
import P.ExplicitBounds.C.CoefficientwiseDegreeBounds
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open ArithmeticCore
namespace SymbolDenominatorBounds
open Polynomial ArithmeticCore.V.Vojta

variable {σ : Type}

def HasBoundedNumerator (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      ArithmeticCore.V.Vojta.Bounded2 s F

theorem pow_le_two_pow_mul4 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem bounded_const_pow {D y g : ℕ} (h : D * y ≤ g) :
    ArithmeticCore.V.Vojta.Bounded2 g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (pow_le_two_pow_mul4 D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem HasBoundedNumerator.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : HasBoundedNumerator D x s q)
    (hs : s ≤ s') :
    HasBoundedNumerator D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hs hb⟩

theorem bounded_numerator_zero (D x s : ℕ) : HasBoundedNumerator D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero s⟩

theorem HasBoundedNumerator.raise_order_of_vanishing {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : HasBoundedNumerator D x s q) (y : ℕ) :
    HasBoundedNumerator D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
      (bounded_const_pow le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem bounded_matrix_mul_entry {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 g (A i j)) (hB : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 h (B i j))
    (i j : Fin n) :
    ArithmeticCore.V.Vojta.Bounded2 (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum Finset.univ _
      fun l _ => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (hA i l) (hB l j)

theorem bounded_matrix_pow_entry {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 g (A i j)) (m : ℕ) (i j : Fin n) :
    ArithmeticCore.V.Vojta.Bounded2 (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (by simp)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
  | succ m ih =>
    rw [pow_succ]
    exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (le_of_eq
        (by ring)) (bounded_matrix_mul_entry (fun i j => ih i j) hA i j)

theorem optionEquivLeft_rename_some2 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem bounded_charpoly_coeff {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 s (A i j)) (k : ℕ) :
    ArithmeticCore.V.Vojta.Bounded2 (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _))
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
            (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_neg2
                (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hA i j) _)))
    · rw [zero_add]; exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega)
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_neg2
              (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hA i j) _))
  have hDetBound := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_det B hB
  have hDetEqCharpoly : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, optionEquivLeft_rename_some2,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, optionEquivLeft_rename_some2]
  have h := (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded hDetBound).2 k
  rw [hDetEqCharpoly] at h
  simpa using h

theorem coeff_comp_c_mul_x {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem charpoly_smul_comp_c_mul_x {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem bounded_numerator_charpoly_coeff {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (integralMatrix2 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hMatrixMap2 : integralMatrix2.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 s (integralMatrix2 i j)) (k : ℕ) :
    HasBoundedNumerator D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((InvariantDegreeBounds.charpoly_natDegree_le A).trans_lt hk)]
    exact bounded_numerator_zero _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * integralMatrix2.charpoly.coeff k, ?_,
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (bounded_const_pow
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (bounded_charpoly_coeff integralMatrix2 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (charpoly_smul_comp_c_mul_x (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeff_comp_c_mul_x, coeff_C_mul, Fintype.card_fin] at h1
  rw [← hMatrixMap2, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem bounded_numerator_normalized_deriv {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, HasBoundedNumerator D x s (g.coeff i)) (i : ℕ) :
    HasBoundedNumerator D (x + 1) (D + s) ((normalizedDerivative n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [normalizedDerivative, coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using bounded_numerator_zero (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_,
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, normalizedDerivative, coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le

theorem denominator_exponent_split {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem hasse_charpoly_numerator_bound_raw {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, HasBoundedNumerator D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    HasBoundedNumerator D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((hasseCharpoly n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := bounded_numerator_normalized_deriv hD hg hc
  choose H hH hErrorBound using hh
  choose G hG hGSpec12 using hc
  let scaledMatrix : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have hMapScaledMatrix : scaledMatrix.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      companionMatrix n (normalizedDerivative n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [scaledMatrix, companionMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have hEntryBound : ∀ i j, ArithmeticCore.V.Vojta.Bounded2 (D + s) (scaledMatrix i j) := by
    intro i j
    simp only [scaledMatrix, Matrix.of_apply]
    split_ifs
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_neg2 (hErrorBound i)
    · exact bounded_const_pow (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
  have hMapMatrixPow : ∀ m, (scaledMatrix ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      companionMatrix n (normalizedDerivative n g) ^ m := fun m => by
    rw [Matrix.map_pow, hMapScaledMatrix, _root_.smul_pow]
  let integralMatrix2 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • scaledMatrix ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have hMatrixMap2 : integralMatrix2.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (companionMatrix n (normalizedDerivative n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [integralMatrix2]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
      Matrix.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hMapPowEntry := congrFun (congrFun (hMapMatrixPow m) i) j
    rw [Matrix.map_apply] at hMapPowEntry
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hMapPowEntry, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, denominator_exponent_split hm', pow_add, pow_add,
      pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have hMatrixCoeffBound : ∀ i j, ArithmeticCore.V.Vojta.Bounded2
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (integralMatrix2 i j) := by
    intro i j
    simp only [integralMatrix2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum (Finset.range (n + 2)) _
        fun m hm => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
        (bounded_const_pow (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (g :=
            2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_))
            (hGSpec12 (m + k)))
            (bounded_matrix_pow_entry hEntryBound m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := bounded_numerator_charpoly_coeff _ integralMatrix2 hMatrixMap2 hMatrixCoeffBound i
  simpa [hasseCharpoly] using this

theorem hasse_charpoly_numerator_bound {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, HasBoundedNumerator D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    HasBoundedNumerator D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((hasseCharpoly n k g).coeff i) := by
  refine (hasse_charpoly_numerator_bound_raw hD hk hg hc hxs i).mono ?_
  have hSuccLeD : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem recursive_symbol_numerator_bound {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, HasBoundedNumerator D x s (g.coeff i)) →
    ∀ q ∈ local_arithmetic_main n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      HasBoundedNumerator D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [local_arithmetic_main] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [local_arithmetic_main, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have hFactorialDvdD : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [local_arithmetic_main] at hq
      obtain ⟨x', hx', h'⟩ := recursive_symbol_numerator_bound hD0 n (x + 1) (D + s) (normalizedDerivative n g) hFactorialDvdD
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (bounded_numerator_normalized_deriv hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have hSuccLeD : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := recursive_symbol_numerator_bound hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (hasseCharpoly n k g) hFactorialDvdD
            (InvariantDegreeBounds.charpoly_natDegree_le _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (hasse_charpoly_numerator_bound hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end SymbolDenominatorBounds
end ArithBounds.ProjectiveEstimates.LevelBounds
