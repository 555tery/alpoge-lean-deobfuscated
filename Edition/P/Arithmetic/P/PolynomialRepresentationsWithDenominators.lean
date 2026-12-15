/- Reading edition
Defines polynomial representations using field generators and an inverted polynomial in
selected generators, then proves closure under arithmetic and algebraic inversion.
-/

import P.Arithmetic.S.SearchPolynomialEvaluationAndDerivations

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateExistenceStep

open MvPolynomial V.SchemeSetting2

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def fieldGenerator (i : ℕ) : prefixField N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem coe_field_generator_of_lt {i : ℕ} (h : i < N) : (fieldGenerator N η i : ℂ) = η i := by simp [fieldGenerator, h]

theorem field_generator_eq_zero_of_ge {i : ℕ} (h : N ≤ i) : fieldGenerator N η i = 0 := by simp [fieldGenerator, not_lt.mpr h]

theorem coe_field_generator_eq_representative : (fun i => (fieldGenerator N η i : ℂ)) = selectCoordinates (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [coe_field_generator_of_lt N η h, select_coordinates_range_of_lt N η h]
  · rw [field_generator_eq_zero_of_ge N η h, representative_or_zero_of_ge _ _ (by simpa using h)]
    simp

theorem adjoin_field_generators_eq_top : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => fieldGenerator N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => fieldGenerator N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (coe_field_generator_of_lt N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, coe_field_generator_of_lt N η hi⟩
  rw [this]
  rfl

def selectedGenerator (l : Fin T.length) : prefixField N η := fieldGenerator N η (T.get l)

def selectedGeneratorSequence : ℕ → prefixField N η := selectCoordinates T (fieldGenerator N η)

theorem selected_generator_of_lt {l : ℕ} (h : l < T.length) : selectedGeneratorSequence N η T l = selectedGenerator N η T ⟨l, h⟩ := by
  simp [selectedGeneratorSequence, selectedGenerator, representative_or_zero_of_lt _ _ h]

theorem selected_generators_eq_fin_family : (fun l : Fin T.length => selectedGeneratorSequence N η T l) = selectedGenerator N η T := funext fun l => selected_generator_of_lt N η T l.2

theorem coe_selected_generator (hT : ∀ i ∈ T, i < N) (l : ℕ) : (selectedGeneratorSequence N η T l : ℂ) = selectCoordinates T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [selectedGeneratorSequence, representative_or_zero_of_lt _ _ h, representative_or_zero_of_lt _ _ h, coe_field_generator_of_lt N η (hT _ (List.getElem_mem h))]
  · simp [selectedGeneratorSequence, representative_or_zero_of_ge _ _ h]

def selectedSubalgebra : Subalgebra ℚ (prefixField N η) := Algebra.adjoin ℚ (Set.range (selectedGenerator N η T))

theorem selected_generator_mem_adjoin (l : ℕ) : selectedGeneratorSequence N η T l ∈ selectedSubalgebra N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [selected_generator_of_lt N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [selectedGeneratorSequence, representative_or_zero_of_ge _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem aeval_sig (a : prefixField N η) (k : ℕ) : aeval (prepend a (fieldGenerator N η)) (sig T k) = selectedGeneratorSequence N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, selectedGeneratorSequence, representative_or_zero_of_lt _ _ h]
  · simp [sig, not_lt.mpr h, selectedGeneratorSequence, representative_or_zero_of_ge _ _ h]

def RepresentableWithDenominator (D : MvPolynomial ℕ ℤ) (y : prefixField N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (prepend (aeval (selectedGeneratorSequence N η T) D)⁻¹ (fieldGenerator N η)) P = y

def Representable (y : prefixField N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (selectedGeneratorSequence N η T) D ≠ 0 ∧ RepresentableWithDenominator N η T D y

variable {N η T}

theorem RepresentableWithDenominator.add {D : MvPolynomial ℕ ℤ} {y z : prefixField N η} :
    RepresentableWithDenominator N η T D y → RepresentableWithDenominator N η T D z → RepresentableWithDenominator N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem RepresentableWithDenominator.mul {D : MvPolynomial ℕ ℤ} {y z : prefixField N η} :
    RepresentableWithDenominator N η T D y → RepresentableWithDenominator N η T D z → RepresentableWithDenominator N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem RepresentableWithDenominator.neg2 {D : MvPolynomial ℕ ℤ} {y : prefixField N η} : RepresentableWithDenominator N η T D y → RepresentableWithDenominator N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem representable_int_cast (D : MvPolynomial ℕ ℤ) (z : ℤ) : RepresentableWithDenominator N η T D z := ⟨C z, by simp⟩

theorem representable_field_generator (D : MvPolynomial ℕ ℤ) (i : ℕ) : RepresentableWithDenominator N η T D (fieldGenerator N η i) := ⟨X (i + 1), by simp⟩

theorem representable_inv_denominator (D : MvPolynomial ℕ ℤ) : RepresentableWithDenominator N η T D (aeval (selectedGeneratorSequence N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem representable_selected_aeval (D E : MvPolynomial ℕ ℤ) : RepresentableWithDenominator N η T D (aeval (selectedGeneratorSequence N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [aeval_sig]⟩

theorem RepresentableWithDenominator.mul_denominator {D E : MvPolynomial ℕ ℤ} {y : prefixField N η} (h : RepresentableWithDenominator N η T D y)
    (hE : aeval (selectedGeneratorSequence N η T) E ≠ 0) : RepresentableWithDenominator N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (prepend (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (prepend (aeval (selectedGeneratorSequence N η T) (D * E))⁻¹ (fieldGenerator N η))
      (prepend (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = prepend (aeval (selectedGeneratorSequence N η T) D)⁻¹ (fieldGenerator N η) := by
    funext i
    cases i with
    | zero =>
      simp only [prepend_zero, map_mul, aeval_X, aeval_bind₁, aeval_sig, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem Representable.add {y z : prefixField N η} : Representable N η T y → Representable N η T z → Representable N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.mul_denominator hE).add (mul_comm E D ▸ hz.mul_denominator hD)⟩

theorem Representable.mul {y z : prefixField N η} : Representable N η T y → Representable N η T z → Representable N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.mul_denominator hE).mul (mul_comm E D ▸ hz.mul_denominator hD)⟩

theorem Representable.neg2 {y : prefixField N η} : Representable N η T y → Representable N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.neg2⟩

theorem degree_compatible_int_cast (z : ℤ) : Representable N η T z := ⟨1, by simp, representable_int_cast 1 z⟩

theorem Representable.pow {y : prefixField N η} (hy : Representable N η T y) (n : ℕ) : Representable N η T (y ^ n) := by
  induction n with
  | zero => simpa using degree_compatible_int_cast (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem degree_compatible_of_mem_adjoin {a : prefixField N η} (ha : a ∈ selectedSubalgebra N η T) : Representable N η T a := by
  obtain ⟨R, d, hd, h⟩ := exists_nat_mul_eq_aeval_int (selectedGenerator N η T) ha
  have hR : aeval (selectedGenerator N η T) R = aeval (selectedGeneratorSequence N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← selected_generators_eq_fin_family]
    rfl
  have hd' : (d : prefixField N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (selectedGeneratorSequence N η T) (C (d : ℤ)) = (d : prefixField N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (selectedGeneratorSequence N η T) (C (d : ℤ)))⁻¹ * aeval (selectedGeneratorSequence N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (representable_inv_denominator _).mul (representable_selected_aeval _ _)

theorem degree_compatible_inv_of_mem_adjoin {a : prefixField N η} (ha : a ∈ selectedSubalgebra N η T) (h0 : a ≠ 0) : Representable N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := exists_nat_mul_eq_aeval_int (selectedGenerator N η T) ha
  have hR : aeval (selectedGenerator N η T) R = aeval (selectedGeneratorSequence N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← selected_generators_eq_fin_family]
    rfl
  have hd' : (d : prefixField N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (selectedGeneratorSequence N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : prefixField N η) * (aeval (selectedGeneratorSequence N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (representable_int_cast _ _).mul (representable_inv_denominator _)

theorem representable_eval_of_representable {y : prefixField N η} (hy : Representable N η T y) (r : Polynomial (selectedSubalgebra N η T)) :
    Representable N η T (r.eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (degree_compatible_of_mem_adjoin a.2).mul (hy.pow n)

theorem Representable.inv_of_is_algebraic {y : prefixField N η} (hy : Representable N η T y) (halg : IsAlgebraic (selectedSubalgebra N η T) y) : Representable N η T y⁻¹ := by
  by_cases hyPos : y = 0
  · simpa [hyPos] using degree_compatible_int_cast (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have hqPos2 : ((q.coeff 0 : selectedSubalgebra N η T) : prefixField N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have hEvalY : q.eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ hyPos)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) y *
      ((q.coeff 0 : selectedSubalgebra N η T) : prefixField N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hEvalY
    change q.divX.eval₂ (algebraMap (selectedSubalgebra N η T) (prefixField N η)) y * y + ((q.coeff 0 : selectedSubalgebra N η T) : prefixField N η) = 0
      at hEvalY
    rw [eq_mul_inv_iff_mul_eq₀ hqPos2, eq_neg_of_add_eq_zero_right hEvalY, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ hyPos, one_mul]
  rw [key]
  exact (representable_eval_of_representable hy _).neg2.mul (degree_compatible_inv_of_mem_adjoin (q.coeff 0).2 hqPos2)

end ArithmeticCore.SearchHeights2.CertificateExistenceStep
