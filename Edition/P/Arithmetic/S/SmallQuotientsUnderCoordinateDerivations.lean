/- Reading edition
Develops closure properties of integral size bounds and small quotient representations,
then shows coordinate derivations, Jacobian-type determinants and integer polynomial
evaluations preserve small quotients with explicit degree bounds.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms.DerivationBounds
open ArithmeticCore.UniformSelection.PolyNorms MvPolynomial

section House
variable {X s : ℕ}

theorem two_le_nat_cast_mul_of_one_le2 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem integral_size_zero (hX : 2 ≤ X) (b : ℕ) : HasComplexGrowthBound X b (0 : IntegralFunctionRing s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [two_le_nat_cast_mul_of_one_le2 hX hr]) b

theorem integral_size_one (hX : 2 ≤ X) (b : ℕ) : HasComplexGrowthBound X b (1 : IntegralFunctionRing s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [two_le_nat_cast_mul_of_one_le2 hX hr])

theorem integral_size_nat_cast (hX : 2 ≤ X) (n : ℕ) : HasComplexGrowthBound X n (n : IntegralFunctionRing s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (two_le_nat_cast_mul_of_one_le2 hX hr) n

theorem integral_size_int_cast {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : HasComplexGrowthBound X b (c : IntegralFunctionRing s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

variable (hH : ComplexGrowthBoundProperties) (hX : 2 ≤ X)
include hH hX

theorem integral_size_mono {a b : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (hab : a ≤ b) : HasComplexGrowthBound X b y :=
  (hH s X a b y y hX).1 h hab

theorem integral_size_neg {b : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X b y) : HasComplexGrowthBound X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem integral_size_add2 {a b : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') :
    HasComplexGrowthBound X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem integral_size_mul {a b : ℕ} {y y' : IntegralFunctionRing s} (h : HasComplexGrowthBound X a y) (h' : HasComplexGrowthBound X b y') :
    HasComplexGrowthBound X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem integral_size_of_small_int_poly {b : ℕ} {P : IntegerPolynomialRing s} (h : Small2 X b P) : HasComplexGrowthBound X b (integralClosureInclusion P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem integral_size_pow {b : ℕ} {y : IntegralFunctionRing s} (h : HasComplexGrowthBound X b y) (k : ℕ) : HasComplexGrowthBound X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using integral_size_one (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact integral_size_mul hH hX ih h

theorem integral_size_sum {ι : Type*} (t : Finset ι) (g : ι → IntegralFunctionRing s) {a : ℕ} (h : ∀ i ∈ t, HasComplexGrowthBound X a (g i)) :
    HasComplexGrowthBound X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using integral_size_zero (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := integral_size_add2 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact integral_size_mono hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : IntermediateFunctionField s}

theorem has_small_quotient_of_integral_size (hX : 2 ≤ X) {b : ℕ} (y : IntegralFunctionRing s) (hy : (y : FunctionFieldAlgebraicClosure s) ∈ K) (h : HasComplexGrowthBound X b y) :
    HasBoundedFractionRepresentation X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, integral_size_one hX b, one_ne_zero, by simp⟩

theorem has_small_quotient_zero (hX : 2 ≤ X) (b : ℕ) : HasBoundedFractionRepresentation X b (0 : K) :=
  ⟨0, 1, by simp, by simp, integral_size_zero hX b, integral_size_one hX b, one_ne_zero,
    by simp⟩

theorem has_small_quotient_one (hX : 2 ≤ X) (b : ℕ) : HasBoundedFractionRepresentation X b (1 : K) :=
  ⟨1, 1, by simp, by simp, integral_size_one hX b, integral_size_one hX b, one_ne_zero,
    by simp⟩

theorem has_small_quotient_int_cast (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : HasBoundedFractionRepresentation X b (c : K) :=
  ⟨(c : IntegralFunctionRing s), 1, by simp, by simp, integral_size_int_cast c hc,
    integral_size_one hX b, one_ne_zero, by simp⟩

variable (hH : ComplexGrowthBoundProperties) (hX : 2 ≤ X)
include hH hX

theorem has_small_quotient_mono {a b : ℕ} {f : K} (h : HasBoundedFractionRepresentation X a f) (hab : a ≤ b) : HasBoundedFractionRepresentation X b f := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  exact ⟨y, z, hy, hz, integral_size_mono hH hX hyHeight hab, integral_size_mono hH hX hHEval2 hab, hZNonneg3, he⟩

theorem has_small_quotient_neg {b : ℕ} {f : K} (h : HasBoundedFractionRepresentation X b f) : HasBoundedFractionRepresentation X b (-f) := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, integral_size_neg hH hX hyHeight, hHEval2, hZNonneg3, ?_⟩
  push_cast
  linear_combination -he

theorem has_small_quotient_mul {a c : ℕ} {f g : K} (h : HasBoundedFractionRepresentation X a f) (h' : HasBoundedFractionRepresentation X c g) : HasBoundedFractionRepresentation X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  obtain ⟨y', z', hy', hz', hyUpper, hzBound4, hzAux5, hOneLeE4⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    integral_size_mul hH hX hyHeight hyUpper, integral_size_mul hH hX hHEval2 hzBound4, mul_ne_zero hZNonneg3 hzAux5, ?_⟩
  push_cast
  linear_combination ((g : FunctionFieldAlgebraicClosure s) * (z' : FunctionFieldAlgebraicClosure s)) * he + (y : FunctionFieldAlgebraicClosure s) * hOneLeE4

theorem has_small_quotient_add {a c : ℕ} {f g : K} (h : HasBoundedFractionRepresentation X a f) (h' : HasBoundedFractionRepresentation X c g) : HasBoundedFractionRepresentation X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  obtain ⟨y', z', hy', hz', hyUpper, hzBound4, hzAux5, hOneLeE4⟩ := h'
  have h1 : HasComplexGrowthBound X (a + c) (y * z') := integral_size_mul hH hX hyHeight hzBound4
  have h2 : HasComplexGrowthBound X (a + c) (y' * z) := by rw [add_comm]; exact integral_size_mul hH hX hyUpper hHEval2
  have h3 := integral_size_add2 hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, integral_size_mono hH hX (integral_size_mul hH hX hHEval2 hzBound4) (by omega),
    mul_ne_zero hZNonneg3 hzAux5, ?_⟩
  push_cast
  linear_combination (z' : FunctionFieldAlgebraicClosure s) * he + (z : FunctionFieldAlgebraicClosure s) * hOneLeE4

omit hH in
theorem has_small_quotient_inv {b : ℕ} {f : K} (h : HasBoundedFractionRepresentation X b f) : HasBoundedFractionRepresentation X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact has_small_quotient_zero hX b
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  have hf' : (f : FunctionFieldAlgebraicClosure s) ≠ 0 := by simpa using hf
  have hz' : (z : FunctionFieldAlgebraicClosure s) ≠ 0 := by simpa using hZNonneg3
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, hHEval2, hyHeight, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem has_small_quotient_sum {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, HasBoundedFractionRepresentation X a (g i)) :
    HasBoundedFractionRepresentation X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using has_small_quotient_zero (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := has_small_quotient_add hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact has_small_quotient_mono hH hX this (le_of_eq (by ring))

theorem has_small_quotient_prod {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, HasBoundedFractionRepresentation X a (g i)) :
    HasBoundedFractionRepresentation X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using has_small_quotient_one (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := has_small_quotient_mul hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact has_small_quotient_mono hH hX this (le_of_eq (by ring))

theorem has_small_quotient_pow {a : ℕ} {f : K} (h : HasBoundedFractionRepresentation X a f) (k : ℕ) : HasBoundedFractionRepresentation X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using has_small_quotient_one (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact has_small_quotient_mul hH hX ih h

theorem has_small_quotient_units_smul {a : ℕ} {f : K} (h : HasBoundedFractionRepresentation X a f) (u : ℤˣ) : HasBoundedFractionRepresentation X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using has_small_quotient_neg hH hX h

end Fraction

section Deriv
variable {s : ℕ}

abbrev intPolyToSubfield (K : IntermediateFunctionField s) : IntegerPolynomialRing s →+* K :=
  (algebraMap (RationalFunctionField4 s) K).comp (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))

theorem intPolyHom_coe_eq (K : IntermediateFunctionField s) (c : IntegerPolynomialRing s) :
    ((intPolyToSubfield K c : K) : FunctionFieldAlgebraicClosure s) = ((integralClosureInclusion c : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) := rfl

theorem derivation_intPolyHom_eq_pderiv (hEval6 : DerivationChainRule) {K : IntermediateFunctionField s} (𝒟 : CoordinateDerivations K) (i : Fin s) (c : IntegerPolynomialRing s) :
    𝒟.D i (intPolyToSubfield K c) = intPolyToSubfield K (pderiv i c) := by
  have hψ : ∀ c : IntegerPolynomialRing s, aeval (coordinateVariable2 K) c = intPolyToSubfield K c := by
    intro c
    have : (aeval (coordinateVariable2 K) : IntegerPolynomialRing s →ₐ[ℤ] K).toRingHom = intPolyToSubfield K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (coordinateVariable2 K) : IntegerPolynomialRing s →ₐ[ℤ] K).toRingHom.comp C) ((intPolyToSubfield K).comp C)) r
      · show aeval (coordinateVariable2 K) (MvPolynomial.X j) = intPolyToSubfield K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, hEval6 K (Fin s) (𝒟.D i) (coordinateVariable2 K) c]
  simp [𝒟.coord]

def derivIntegralBound (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem small_quotient_derivation_of_integral (hH : ComplexGrowthBoundProperties) (hS : SmallPolynomialProperties) (hM : MinpolyAndComplementaryFactorBounds) (hEval6 : DerivationChainRule)
    {X b N : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} [FiniteDimensional (RationalFunctionField4 s) K] (𝒟 : CoordinateDerivations K) (i : Fin s)
    (hN : Module.finrank (RationalFunctionField4 s) K ≤ N) (y : IntegralFunctionRing s) (hy : (y : FunctionFieldAlgebraicClosure s) ∈ K) (hyHeight : HasComplexGrowthBound X b y) :
    HasBoundedFractionRepresentation X (derivIntegralBound N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨hOff2, hIndexWeightEq, -⟩ := hM X b N s K y hy hX hN hyHeight
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (IntegerPolynomialRing s) y := ⟨_, rfl⟩
  rw [← hm] at hOff2 hIndexWeightEq
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at hIndexWeightEq
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at hOff2
  obtain ⟨Y, hYProperty⟩ : ∃ Y : K, (Y : FunctionFieldAlgebraicClosure s) = y := ⟨⟨y, hy⟩, rfl⟩
  have hYEq7 : (⟨y, hy⟩ : K) = Y := Subtype.ext hYProperty.symm
  rw [hYEq7]
  have hv1 : ∀ c : IntegerPolynomialRing s, K.val (intPolyToSubfield K c) = (IntegralFunctionRing s).val (integralClosureInclusion c) := fun _ => rfl
  have hVSpec3 : K.val Y = (IntegralFunctionRing s).val y := hYProperty
  have hint : IsIntegral (IntegerPolynomialRing s) y := integralClosure.isIntegral y
  have hRoot5 : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (IntegerPolynomialRing s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have hDerivative : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have hIntegral48 : IsIntegral (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (RationalFunctionField4 s) hIntegral48
    have heq : minpoly (IntegerPolynomialRing s) (y : FunctionFieldAlgebraicClosure s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (RationalFunctionField4 s) (y : FunctionFieldAlgebraicClosure s)).Separable :=
      (minpoly.irreducible hIntegral48.tower_top).separable
    have hNonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval (RationalFunctionField4 s) (y : FunctionFieldAlgebraicClosure s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hNonzero
    intro h0
    apply hNonzero
    have := Polynomial.aeval_algebraMap_apply (FunctionFieldAlgebraicClosure s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have hSum : ∑ k ∈ Finset.range (n + 1), intPolyToSubfield K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (IntegralFunctionRing s).val hRoot5
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, hVSpec3]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), intPolyToSubfield K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), intPolyToSubfield K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * intPolyToSubfield K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_intPolyHom_eq_pderiv hEval6]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [hSum, map_zero] at hD
  have hSumEstimate2 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, integralClosureInclusion (m.coeff (k + 1)) * ((k + 1 : ℕ) : IntegralFunctionRing s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)),
      map_natCast (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)), map_one (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)), Nat.cast_succ]
  have hA : (IntegralFunctionRing s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), intPolyToSubfield K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [hSumEstimate2, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, hVSpec3]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : IntegralFunctionRing s, B = ∑ k ∈ Finset.range (n + 1), integralClosureInclusion (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (IntegralFunctionRing s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * intPolyToSubfield K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, hVSpec3]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have hLogNonneg3 : HasComplexGrowthBound X (derivIntegralBound N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [hSumEstimate2]
    have hValLe7 : ∀ k ∈ Finset.range n,
        HasComplexGrowthBound X (e + N + N * b) (integralClosureInclusion (m.coeff (k + 1)) * ((k + 1 : ℕ) : IntegralFunctionRing s) * y ^ k) := by
      intro k hUpper13
      have hkLe : k + 1 ≤ N := by have := Finset.mem_range.mp hUpper13; omega
      have h1 := integral_size_of_small_int_poly hH hX (hOff2.2 (k + 1))
      have h2 : HasComplexGrowthBound X N ((k + 1 : ℕ) : IntegralFunctionRing s) := integral_size_mono hH hX (integral_size_nat_cast hX (k + 1)) hkLe
      have h3 : HasComplexGrowthBound X (N * b) (y ^ k) :=
        integral_size_mono hH hX (integral_size_pow hH hX hyHeight k) (Nat.mul_le_mul_right b (by omega))
      exact integral_size_mul hH hX (integral_size_mul hH hX h1 h2) h3
    have := integral_size_sum hH hX _ _ hValLe7
    refine integral_size_mono hH hX this ?_
    rw [Finset.card_range, derivIntegralBound, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hBAux8 : HasComplexGrowthBound X (derivIntegralBound N b s) (-B) := by
    refine integral_size_neg hH hX ?_
    rw [hB]
    have hValLe7 : ∀ k ∈ Finset.range (n + 1),
        HasComplexGrowthBound X (2 * e + N * b) (integralClosureInclusion (pderiv i (m.coeff k)) * y ^ k) := by
      intro k hUpper13
      have h1 := integral_size_of_small_int_poly hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (hOff2.2 k))
      have h3 : HasComplexGrowthBound X (N * b) (y ^ k) :=
        integral_size_mono hH hX (integral_size_pow hH hX hyHeight k) (Nat.mul_le_mul_right b (hk k hUpper13))
      exact integral_size_mul hH hX h1 h3
    have := integral_size_sum hH hX _ _ hValLe7
    refine integral_size_mono hH hX this ?_
    rw [Finset.card_range, derivIntegralBound, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, hBAux8, hLogNonneg3, hDerivative, ?_⟩
  · show (IntegralFunctionRing s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (IntegralFunctionRing s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (IntegralFunctionRing s).val _ = (IntegralFunctionRing s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def derivQuotientBound (b : ℕ) : ℕ := 4 * b + 2 * derivIntegralBound b b b + 1

theorem small_quotient_derivation (hH : ComplexGrowthBoundProperties) (hS : SmallPolynomialProperties) (hM : MinpolyAndComplementaryFactorBounds) (hEval6 : DerivationChainRule)
    {X b : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} [FiniteDimensional (RationalFunctionField4 s) K] (𝒟 : CoordinateDerivations K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (RationalFunctionField4 s) K ≤ b) {f : K} (h : HasBoundedFractionRepresentation X b f) :
    HasBoundedFractionRepresentation X (derivQuotientBound b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, hyHeight, hHEval2, hZNonneg3, he⟩ := h
  have hz' : (z : FunctionFieldAlgebraicClosure s) ≠ 0 := by simpa using hZNonneg3
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : FunctionFieldAlgebraicClosure s) = (y : FunctionFieldAlgebraicClosure s) * (z : FunctionFieldAlgebraicClosure s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := has_small_quotient_of_integral_size (K := K) hX y hy hyHeight
  have hZInv := has_small_quotient_inv hX (has_small_quotient_of_integral_size (K := K) hX z hz hHEval2)
  have hDRelation := small_quotient_derivation_of_integral hH hS hM hEval6 hX 𝒟 i hK y hy hyHeight
  have hDZero := small_quotient_derivation_of_integral hH hS hM hEval6 hX 𝒟 i hK z hz hHEval2
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := has_small_quotient_mul hH hX hY (has_small_quotient_mul hH hX (has_small_quotient_neg hH hX (has_small_quotient_pow hH hX hZInv 2)) hDZero)
  have t2 := has_small_quotient_mul hH hX hZInv hDRelation
  refine has_small_quotient_mono hH hX (has_small_quotient_add hH hX t1 t2) ?_
  have : derivIntegralBound b b s ≤ derivIntegralBound b b b := by unfold derivIntegralBound; gcongr
  rw [derivQuotientBound]
  omega

end Deriv

section HeightEstimates2
variable {s : ℕ}

def derivDetBound (b : ℕ) : ℕ := b.factorial * (b * derivQuotientBound b + 1)

theorem small_quotient_derivation_det (hH : ComplexGrowthBoundProperties) (hS : SmallPolynomialProperties) (hM : MinpolyAndComplementaryFactorBounds) (hEval6 : DerivationChainRule)
    {X b : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} [FiniteDimensional (RationalFunctionField4 s) K] (𝒟 : CoordinateDerivations K)
    (hs : s ≤ b) (hK : Module.finrank (RationalFunctionField4 s) K ≤ b) (v : Fin s → K) (hWitness : ∀ a, HasBoundedFractionRepresentation X b (v a)) :
    HasBoundedFractionRepresentation X (derivDetBound b) (𝒟.det v) := by
  classical
  rw [CoordinateDerivations.det, Matrix.det_apply]
  have hValLe7 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      HasBoundedFractionRepresentation X (b * derivQuotientBound b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine has_small_quotient_units_smul hH hX ?_ _
    have := has_small_quotient_prod hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := derivQuotientBound b) (fun i _ => by simpa using small_quotient_derivation hH hS hM hEval6 hX 𝒟 i hs hK (hWitness (σ i)))
    refine has_small_quotient_mono hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := has_small_quotient_sum hH hX _ _ hValLe7
  refine has_small_quotient_mono hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, derivDetBound]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def polyEvalBound (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem small_quotient_aeval (hH : ComplexGrowthBoundProperties) {X b : ℕ} (hX : 2 ≤ X) {K : IntermediateFunctionField s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (hWitness : ∀ i, HasBoundedFractionRepresentation X b (v i))
    (hP : Small2 X b P) : HasBoundedFractionRepresentation X (polyEvalBound b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have hIndexWeightEq : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hIndexWeightEq d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have hValLe7 : ∀ d ∈ P.support,
      HasBoundedFractionRepresentation X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : HasBoundedFractionRepresentation X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine has_small_quotient_int_cast hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : HasBoundedFractionRepresentation X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := has_small_quotient_prod hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => has_small_quotient_mono hH hX (has_small_quotient_pow hH hX (hWitness i) (d i)) (Nat.mul_le_mul_right b (hIndexWeightEq d hd i)))
      refine has_small_quotient_mono hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact has_small_quotient_mul hH hX hc hm
  have := has_small_quotient_sum hH hX _ _ hValLe7
  refine has_small_quotient_mono hH hX this ?_
  rw [polyEvalBound]
  exact Nat.mul_le_mul hcard le_rfl

def combinedDerivationBound (b : ℕ) : ℕ := derivQuotientBound b + derivDetBound b + polyEvalBound b

end HeightEstimates2

end ArithmeticCore.UniformSelection.PolyNorms.DerivationBounds

namespace ArithmeticCore.UniformSelection.PolyNorms

theorem derivation_bounds_hold : FieldBoundsFromAlgebraicInputs := by
  intro hS hH hM hEval6
  refine ⟨DerivationBounds.combinedDerivationBound, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ DerivationBounds.combinedDerivationBound b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨DerivationBounds.has_small_quotient_inv hX hf, fun i => ?_⟩, fun v hWitness => ?_, fun ι _ v P hι hWitness hP => ?_⟩
  · exact DerivationBounds.has_small_quotient_mono hH hX (DerivationBounds.small_quotient_derivation hH hS hM hEval6 hX 𝒟 i hs hK hf)
      (hle (by unfold DerivationBounds.combinedDerivationBound; omega))
  · exact DerivationBounds.has_small_quotient_mono hH hX (DerivationBounds.small_quotient_derivation_det hH hS hM hEval6 hX 𝒟 hs hK v hWitness)
      (hle (by unfold DerivationBounds.combinedDerivationBound; omega))
  · exact DerivationBounds.has_small_quotient_mono hH hX (DerivationBounds.small_quotient_aeval hH hX v P hι hWitness hP)
      (hle (by unfold DerivationBounds.combinedDerivationBound; omega))

end ArithmeticCore.UniformSelection.PolyNorms
