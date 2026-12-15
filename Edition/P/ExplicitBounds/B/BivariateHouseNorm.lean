/- Reading edition
Defines the sum of coefficient houses for bivariate integral polynomials and bounds it
under arithmetic, partial differentiation, and explicit coefficient size constraints.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K]

def bivariateHouseNorm (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section CoefficientNorms
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def coeffSum (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeff_sum_eq_sum_of_support_subset (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    coeffSum f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem coeff_norm_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ coeffSum f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_coeff_norm (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ coeffSum f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact coeff_norm_nonneg hnn p

private theorem coeff_norm_zero : coeffSum f (0 : R[X]) = 0 := by
  simp [coeffSum]

private theorem coeff_sum_monomial (h0 : f 0 = 0) (n : ℕ) (c : R) : coeffSum f (monomial n c) =
    f c := by
  rw [coeff_sum_eq_sum_of_support_subset h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem coeff_sum_add_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    coeffSum f (p + q) ≤ coeffSum f p + coeffSum f q := by
  rw [coeff_sum_eq_sum_of_support_subset h0 (support_add (p := p) (q := q)),
    coeff_sum_eq_sum_of_support_subset h0 (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_eq_sum_of_support_subset h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact hSubadditive _ _

private theorem coeff_sum_sum_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : coeffSum f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSum f (g i) :=
  Finset.le_sum_of_subadditive (coeffSum f) coeff_norm_zero.le (coeff_sum_add_le h0 hSubadditive) s g

private theorem coeff_sum_mul_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    coeffSum f (p * q) ≤ coeffSum f p * coeffSum f q := by
  calc coeffSum f (p * q)
      = coeffSum f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, coeffSum f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        coeff_sum_sum_le h0 hSubadditive _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffSum f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => coeff_sum_sum_le h0 hSubadditive _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [coeff_sum_monomial h0]; exact hmul _ _
    _ = coeffSum f p * coeffSum f q := by rw [coeffSum, coeffSum, Finset.sum_mul_sum]

private theorem nsmul_le_mul (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hSubadditive (m • a) a]

private theorem coeff_norm_derivative_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : coeffSum f (derivative p) ≤ p.natDegree * coeffSum f p := by
  calc coeffSum f (derivative p)
      = coeffSum f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, coeffSum f (C (p.coeff n * n) * X ^ (n - 1)) := coeff_sum_sum_le h0 hSubadditive _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, coeff_sum_monomial h0, ← nsmul_eq_mul']
        exact (nsmul_le_mul h0 hSubadditive n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * coeffSum f p := by rw [coeffSum, Finset.mul_sum]

end CoefficientNorms

private def integralHouse (a : 𝓞 K) : ℝ := house (a : K)

private theorem integral_house_zero : integralHouse (0 : 𝓞 K) = 0 := by
  simp [integralHouse, house]

private theorem integral_house_nonneg (a : 𝓞 K) : 0 ≤ integralHouse a := house_nonneg _

private theorem integral_house_add_le (a b : 𝓞 K) : integralHouse (a + b) ≤ integralHouse a + integralHouse b := by
  simpa [integralHouse] using house_add_le (a : K) b

private theorem integral_house_mul_le (a b : 𝓞 K) : integralHouse (a * b) ≤ integralHouse a * integralHouse b := by
  simpa [integralHouse] using house_mul_le (a : K) b

private def polynomialHouseNorm (p : (𝓞 K)[X]) : ℝ := coeffSum integralHouse p

private theorem polynomial_house_norm_zero : polynomialHouseNorm (0 : (𝓞 K)[X]) = 0 := coeff_norm_zero

private theorem polynomial_house_norm_nonneg (p : (𝓞 K)[X]) : 0 ≤ polynomialHouseNorm p :=
  coeff_norm_nonneg integral_house_nonneg p

private theorem polynomial_house_norm_add_le (p q : (𝓞 K)[X]) :
    polynomialHouseNorm (p + q) ≤ polynomialHouseNorm p + polynomialHouseNorm q :=
  coeff_sum_add_le integral_house_zero integral_house_add_le p q

private theorem polynomial_house_norm_mul_le (p q : (𝓞 K)[X]) :
    polynomialHouseNorm (p * q) ≤ polynomialHouseNorm p * polynomialHouseNorm q :=
  coeff_sum_mul_le integral_house_zero integral_house_add_le integral_house_mul_le p q

private theorem bivariate_house_norm_eq_coeff_norm (P : (𝓞 K)[X][X]) : bivariateHouseNorm P = coeffSum polynomialHouseNorm P := rfl

theorem bivariate_house_norm_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ bivariateHouseNorm P :=
  coeff_norm_nonneg polynomial_house_norm_nonneg P

theorem house_coeff_le_bivariate_house_norm (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ bivariateHouseNorm P :=
  (coeff_le_coeff_norm integral_house_zero integral_house_nonneg (P.coeff i) j).trans
    ((coeff_le_coeff_norm polynomial_house_norm_zero polynomial_house_norm_nonneg P i).trans_eq
        (bivariate_house_norm_eq_coeff_norm P).symm)

theorem bivariate_house_norm_C (p : (𝓞 K)[X]) :
    bivariateHouseNorm (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [bivariate_house_norm_eq_coeff_norm, ← monomial_zero_left, coeff_sum_monomial polynomial_house_norm_zero]
  rfl

theorem bivariate_house_norm_add_le (P Q : (𝓞 K)[X][X]) : bivariateHouseNorm (P + Q) ≤ bivariateHouseNorm P + bivariateHouseNorm Q :=
  coeff_sum_add_le polynomial_house_norm_zero polynomial_house_norm_add_le P Q

theorem bivariate_house_norm_mul_le (P Q : (𝓞 K)[X][X]) : bivariateHouseNorm (P * Q) ≤ bivariateHouseNorm P * bivariateHouseNorm Q :=
  coeff_sum_mul_le polynomial_house_norm_zero polynomial_house_norm_add_le polynomial_house_norm_mul_le P Q

theorem bivariate_house_norm_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) : bivariateHouseNorm (P ^ n) ≤ max 1 (bivariateHouseNorm P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, bivariate_house_norm_eq_coeff_norm, ← C_1, ← monomial_zero_left,
      coeff_sum_monomial polynomial_house_norm_zero, polynomialHouseNorm, ← C_1, ← monomial_zero_left,
      coeff_sum_monomial integral_house_zero, integralHouse]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (bivariate_house_norm_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _) (bivariate_house_norm_nonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem bivariate_house_norm_derivative_le (P : (𝓞 K)[X][X]) :
    bivariateHouseNorm (derivative P) ≤ P.natDegree * bivariateHouseNorm P :=
  coeff_norm_derivative_le polynomial_house_norm_zero polynomial_house_norm_add_le polynomial_house_norm_nonneg P

theorem house_norm_coeff_derivative_le (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    bivariateHouseNorm (P.sum fun i p => monomial i (derivative p)) ≤ n * bivariateHouseNorm P := by
  rw [bivariate_house_norm_eq_coeff_norm, bivariate_house_norm_eq_coeff_norm, Polynomial.sum_def]
  calc coeffSum polynomialHouseNorm (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, coeffSum polynomialHouseNorm (monomial i (derivative (P.coeff i))) :=
        coeff_sum_sum_le polynomial_house_norm_zero polynomial_house_norm_add_le _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * polynomialHouseNorm (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [coeff_sum_monomial polynomial_house_norm_zero]
        exact (coeff_norm_derivative_le integral_house_zero integral_house_add_le integral_house_nonneg _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (polynomial_house_norm_nonneg _)
    _ = n * coeffSum polynomialHouseNorm P := by rw [coeffSum, Finset.mul_sum]

private theorem house_coeff_le_exp_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : HasBivariateSizeBound P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem bivariate_house_norm_le_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : HasBivariateSizeBound P n Λ) :
    bivariateHouseNorm P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [bivariate_house_norm_eq_coeff_norm, coeff_sum_eq_sum_of_support_subset polynomial_house_norm_zero
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), polynomialHouseNorm (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [polynomialHouseNorm, coeff_sum_eq_sum_of_support_subset integral_house_zero
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), integralHouse ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => house_coeff_le_exp_of_sized h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem sized_of_bivariate_house_norm_le {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hNatDegreeLe2 : P.natDegree ≤ n)
    (hCoeffDegreeLe : ∀ i, (P.coeff i).natDegree ≤ n) (h : bivariateHouseNorm P ≤ Real.exp Λ) : HasBivariateSizeBound P n Λ := by
  refine ⟨hNatDegreeLe2, fun i => ⟨hCoeffDegreeLe i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((house_coeff_le_bivariate_house_norm P i j).trans h)

end ArithBounds.FunctionFieldReduction
