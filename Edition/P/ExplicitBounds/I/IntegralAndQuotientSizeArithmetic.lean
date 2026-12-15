/- Reading edition
Derives explicit size bounds for integral elements and their quotients under arithmetic
operations, powers, finite sums, finite products and multiplication by integer units.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section

namespace ArithBounds.Construction6.FieldOperationSizeBounds
open ArithBounds.Construction6 MvPolynomial

section House

variable {X s : ℕ}

private theorem two_le_mul_of_one_le_right (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem evaluation_bound_zero (hX : 2 ≤ X) (b : ℕ) : HasEvaluationBound X b (0 : IntegralClosureRing s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [two_le_mul_of_one_le_right hX hr]) b

theorem evaluation_bound_one (hX : 2 ≤ X) (b : ℕ) : HasEvaluationBound X b (1 : IntegralClosureRing s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [two_le_mul_of_one_le_right hX hr])

theorem evaluation_bound_nat_cast (hX : 2 ≤ X) (n : ℕ) : HasEvaluationBound X n (n : IntegralClosureRing s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_mul_of_one_le_right hX hr) n

theorem evaluation_bound_int_cast {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : HasEvaluationBound X b (c : IntegralClosureRing s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have hAbsCastLe : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using hAbsCastLe
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : IntegralSizeClosure) (hX : 2 ≤ X)
include hH hX

theorem evaluation_bound_mono {a b : ℕ} {y : IntegralClosureRing s} (h : HasEvaluationBound X a y) (hab :
    a ≤ b) : HasEvaluationBound X b y :=
  (hH s X a b y y hX).1 h hab

theorem evaluation_bound_neg {b : ℕ} {y : IntegralClosureRing s} (h : HasEvaluationBound X b y) : HasEvaluationBound X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem evaluation_bound_add {a b : ℕ} {y y' : IntegralClosureRing s} (h : HasEvaluationBound X a y) (h' : HasEvaluationBound X b y') :
    HasEvaluationBound X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem evaluation_bound_mul {a b : ℕ} {y y' : IntegralClosureRing s} (h : HasEvaluationBound X a y) (h' : HasEvaluationBound X b y') :
    HasEvaluationBound X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem integral_size_int_poly_embed {b : ℕ} {P : IntPoly s} (h : Small2 X b P) : HasEvaluationBound X b (intPolyEmbed P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem evaluation_bound_pow {b : ℕ} {y : IntegralClosureRing s} (h : HasEvaluationBound X b y) (k : ℕ) :
    HasEvaluationBound X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using evaluation_bound_one (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact evaluation_bound_mul hH hX ih h

theorem evaluation_bound_sum {ι : Type*} (t : Finset ι) (g : ι → IntegralClosureRing s) {a : ℕ}
    (h : ∀ i ∈ t, HasEvaluationBound X a (g i)) : HasEvaluationBound X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using evaluation_bound_zero (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine evaluation_bound_mono hH hX (evaluation_bound_add hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : FiniteSubfield s}

theorem fraction_bound_of_evaluation_bound (hX : 2 ≤ X) {b : ℕ} (y : IntegralClosureRing s) (hy : (y : FracClosure s) ∈ K)
    (h : HasEvaluationBound X b y) :
    HasSmallQuotient X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, evaluation_bound_one hX b, one_ne_zero, by simp⟩

theorem has_small_quotient_zero (hX : 2 ≤ X) (b : ℕ) : HasSmallQuotient X b (0 : K) :=
  ⟨0, 1, by simp, by simp, evaluation_bound_zero hX b, evaluation_bound_one hX b, one_ne_zero, by simp⟩

theorem has_small_quotient_one (hX : 2 ≤ X) (b : ℕ) : HasSmallQuotient X b (1 : K) :=
  ⟨1, 1, by simp, by simp, evaluation_bound_one hX b, evaluation_bound_one hX b, one_ne_zero, by simp⟩

theorem has_small_quotient_int_cast (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : HasSmallQuotient X b (c : K) :=
  ⟨c, 1, by simp, by simp, evaluation_bound_int_cast c hc, evaluation_bound_one hX b, one_ne_zero, by simp⟩

variable (hH : IntegralSizeClosure) (hX : 2 ≤ X)
include hH hX

theorem fraction_bound_mono {a b : ℕ} {f : K} (h : HasSmallQuotient X a f) (hab : a ≤ b) : HasSmallQuotient X b f :=
  let ⟨y, z, hy, hz, hYBound20, hZBound6, hZNonneg3, he⟩ := h
  ⟨y, z, hy, hz, evaluation_bound_mono hH hX hYBound20 hab, evaluation_bound_mono hH hX hZBound6 hab, hZNonneg3, he⟩

theorem fraction_bound_neg {b : ℕ} {f : K} (h : HasSmallQuotient X b f) : HasSmallQuotient X b (-f) := by
  obtain ⟨y, z, hy, hz, hYBound20, hZBound6, hZNonneg3, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, evaluation_bound_neg hH hX hYBound20, hZBound6, hZNonneg3, ?_⟩
  push_cast
  linear_combination -he

theorem fraction_bound_mul {a c : ℕ} {f g : K} (h : HasSmallQuotient X a f) (h' : HasSmallQuotient X c g) :
    HasSmallQuotient X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, hYBound20, hZBound6, hZNonneg3, he⟩ := h
  obtain ⟨y', z', hy', hz', hYPrimeBound2, hZPrimeBound2, hZPrimeNeZero, hOneLeE4⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    evaluation_bound_mul hH hX hYBound20 hYPrimeBound2, evaluation_bound_mul hH hX hZBound6 hZPrimeBound2,
        mul_ne_zero hZNonneg3 hZPrimeNeZero, ?_⟩
  push_cast
  linear_combination ((g : FracClosure s) * z') * he + (y : FracClosure s) * hOneLeE4

theorem has_small_quotient_add {a c : ℕ} {f g : K} (h : HasSmallQuotient X a f) (h' : HasSmallQuotient X c g) :
    HasSmallQuotient X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, hYBound20, hZBound6, hZNonneg3, he⟩ := h
  obtain ⟨y', z', hy', hz', hYPrimeBound2, hZPrimeBound2, hZPrimeNeZero, hOneLeE4⟩ := h'
  have hnum := evaluation_bound_add hH hX (evaluation_bound_mul hH hX hYBound20 hZPrimeBound2)
      (evaluation_bound_mul hH hX hZBound6 hYPrimeBound2)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, evaluation_bound_mono hH hX (evaluation_bound_mul hH hX hZBound6 hZPrimeBound2) (by omega),
    mul_ne_zero hZNonneg3 hZPrimeNeZero, ?_⟩
  push_cast
  linear_combination (z' : FracClosure s) * he + (z : FracClosure s) * hOneLeE4

omit hH in
theorem has_small_quotient_inv {b : ℕ} {f : K} (h : HasSmallQuotient X b f) : HasSmallQuotient X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using has_small_quotient_zero hX b
  obtain ⟨y, z, hy, hz, hYBound20, hZBound6, hZNonneg3, he⟩ := h
  have hf' : (f : FracClosure s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, hZNonneg3] at he
  refine ⟨z, y, hz, hy, hZBound6, hYBound20, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem has_small_quotient_sum {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, HasSmallQuotient X a (g i)) :
    HasSmallQuotient X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using has_small_quotient_zero (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact fraction_bound_mono hH hX (has_small_quotient_add hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem has_small_quotient_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, HasSmallQuotient X a (g i)) :
    HasSmallQuotient X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using has_small_quotient_one (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact fraction_bound_mul hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem has_small_quotient_pow {a : ℕ} {f : K} (h : HasSmallQuotient X a f) (k : ℕ) : HasSmallQuotient X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using has_small_quotient_one (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact fraction_bound_mul hH hX ih h

theorem has_small_quotient_int_unit_smul {a : ℕ} {f : K} (h : HasSmallQuotient X a f) (u : ℤˣ) : HasSmallQuotient X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using fraction_bound_neg hH hX h

end Fraction

end ArithBounds.Construction6.FieldOperationSizeBounds
