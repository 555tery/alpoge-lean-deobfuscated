/- Reading edition
Constructs an ideal controlling elements and their derivatives to compare a normalized
root product with a sum of nearby root differences.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.AtlasAssembly

open Polynomial

namespace RootProductDifferentialCongruence

variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω)

private def derivativeIntegralSubring : Subring Ω where
  carrier := {y | y ∈ O ∧ D y ∈ O}
  mul_mem' := by
    rintro y z ⟨hy, hDy3⟩ ⟨hz, hDz⟩
    refine ⟨mul_mem hy hz, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy hDz) (mul_mem hz hDy3)
  one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  add_mem' := by
    rintro y z ⟨hy, hDy3⟩ ⟨hz, hDz⟩
    exact ⟨add_mem hy hz, by rw [map_add]; exact add_mem hDy3 hDz⟩
  zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
  neg_mem' := by
    rintro y ⟨hy, hDy3⟩
    exact ⟨neg_mem hy, by rw [map_neg]; exact neg_mem hDy3⟩

omit [CharZero Ω] in
private lemma valuation_mul_lt_one_of_mem_of_lt_one {y z : Ω} (hy : y ∈ O) (hz : O.valuation z < 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff y).mpr hy)) hz

private def derivativeSmallIdeal : Ideal (derivativeIntegralSubring O D) where
  carrier := {y | O.valuation (y : Ω) < 1 ∧ O.valuation (D y) < 1}
  add_mem' := by
    rintro y z ⟨hy, hDy3⟩ ⟨hz, hDz⟩
    refine ⟨?_, ?_⟩
    · simpa using O.valuation.map_add_lt hy hz
    · simpa using O.valuation.map_add_lt hDy3 hDz
  zero_mem' := by simp
  smul_mem' := by
    rintro ⟨c, hc, hDAux2⟩ ⟨y, hy, hDy⟩ ⟨hy', hDy3⟩
    refine ⟨valuation_mul_lt_one_of_mem_of_lt_one O hc hy', ?_⟩
    change O.valuation (D (c * y)) < 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact O.valuation.map_add_lt (valuation_mul_lt_one_of_mem_of_lt_one O hc hDy3)
      (by rw [mul_comm]; exact valuation_mul_lt_one_of_mem_of_lt_one O hDAux2 hy')

private lemma deriv_div_eq_mul_log_deriv_sub (y z : Ω) (hz : z ≠ 0) : D (y / z) = y / z * (D y / y - D z / z) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma div_mem_derivative_integral_subring {ρ d : Ω} (hρ : ρ ≠ 0) (hd : O.valuation d ≤ O.valuation ρ)
    (hLogDerivRho : D ρ / ρ ∈ O) (hLogDerivD : D d / d ∈ O) : d / ρ ∈ derivativeIntegralSubring O D := by
  have h : d / ρ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hd zero_le
  refine ⟨h, ?_⟩
  rw [deriv_div_eq_mul_log_deriv_sub D d ρ hρ]
  exact mul_mem h (sub_mem hLogDerivD hLogDerivRho)

private lemma div_and_deriv_valuation_lt_one {ρ d : Ω} (hd : O.valuation ρ < O.valuation d)
    (hLogDerivRho : D ρ / ρ ∈ O) (hLogDerivD : D d / d ∈ O) :
    O.valuation (ρ / d) < 1 ∧ O.valuation (D (ρ / d)) < 1 := by
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact not_lt_of_ge zero_le hd
  have h : O.valuation (ρ / d) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd)).mpr hd
  refine ⟨h, ?_⟩
  rw [deriv_div_eq_mul_log_deriv_sub D ρ d hDNeZero, mul_comm]
  exact valuation_mul_lt_one_of_mem_of_lt_one O (sub_mem hLogDerivRho hLogDerivD) h

private lemma root_product_error_mem_ideal {n m : ℕ} {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)} {l : Fin n}
    (ha : a ≠ 0) (hρ : ρ ≠ 0) (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ)
    (hcard : U.card = m + 1) (hLogDerivRho : D ρ / ρ ∈ O)
    (hLogDerivDiff : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ e ∈ derivativeSmallIdeal O D, (e : Ω) = splitPolyHasseDerivEval a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) -
      ∑ k ∈ U, (x l - x k) / ρ := by
  have hlt : ∀ k ∈ Uᶜ, O.valuation ρ < O.valuation (x l - x k) := fun k hk =>
    lt_of_not_ge fun h => Finset.mem_compl.mp hk ((hU k).mpr h)
  have hNonzero : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have h' := hlt k hk
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le h'
  have hu : ∀ k ∈ U, (x l - x k) / ρ ∈ derivativeIntegralSubring O D := fun k hk =>
    div_mem_derivative_integral_subring O D hρ ((hU k).mp hk) hLogDerivRho (hLogDerivDiff k)
  have hw : ∀ k ∈ Uᶜ, O.valuation (ρ / (x l - x k)) < 1 ∧
      O.valuation (D (ρ / (x l - x k))) < 1 := fun k hk =>
    div_and_deriv_valuation_lt_one O D (hlt k hk) hLogDerivRho (hLogDerivDiff k)
  have hW6 : ∀ k ∈ Uᶜ, ρ / (x l - x k) ∈ derivativeIntegralSubring O D := fun k hk =>
    ⟨(O.valuation_le_one_iff _).mp (hw k hk).1.le, (O.valuation_le_one_iff _).mp (hw k hk).2.le⟩
  let A : (derivativeIntegralSubring O D)[X] := ∏ k ∈ U.attach, (X + C ⟨_, hu k k.2⟩)
  let B : (derivativeIntegralSubring O D)[X] := ∏ k ∈ Uᶜ.attach, (1 + C ⟨_, hW6 k k.2⟩ * X)
  have hB : B - 1 ∈ Ideal.map (C : derivativeIntegralSubring O D →+* (derivativeIntegralSubring O D)[X])
      (derivativeSmallIdeal O D) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    simp only [B, map_prod, map_add, map_one]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ?_, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (show (⟨_, hW6 k k.2⟩ : derivativeIntegralSubring O D) ∈ derivativeSmallIdeal O D from hw k k.2))
  have hcoeff : (A * (B - 1)).coeff m ∈ derivativeSmallIdeal O D :=
    Ideal.mem_map_C_iff.mp (Ideal.mul_mem_left _ A hB) m
  refine ⟨_, hcoeff, ?_⟩
  set geomProduct : Polynomial Ω := ∏ k ∈ U, (X + C ((x l - x k) / ρ)) with hA3
  set PB : Polynomial Ω := ∏ k ∈ Uᶜ, (1 + C (ρ / (x l - x k)) * X) with hBControl
  have hMapEq21 : A.map (derivativeIntegralSubring O D).subtype = geomProduct := by
    simp only [A, Polynomial.map_prod, Polynomial.map_add, map_X, map_C]
    exact Finset.prod_attach U (fun k => X + C ((x l - x k) / ρ))
  have hMapEq37 : B.map (derivativeIntegralSubring O D).subtype = PB := by
    simp only [B, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      Polynomial.map_one]
    exact Finset.prod_attach Uᶜ (fun k => 1 + C (ρ / (x l - x k)) * X)
  have hMapEq12 : ((A * (B - 1)).coeff m : Ω) = (geomProduct * PB).coeff m - geomProduct.coeff m := by
    have h := Polynomial.coeff_map (derivativeIntegralSubring O D).subtype (p := A * (B - 1)) m
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, hMapEq21, hMapEq37, mul_sub,
      mul_one, coeff_sub] at h
    exact h.symm
  have hA : geomProduct.coeff m = ∑ k ∈ U, (x l - x k) / ρ := by
    rw [hA3, Finset.prod_X_add_C_coeff _ _ (by rw [hcard]; omega), hcard,
      Nat.add_sub_cancel_left, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hProdBound : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr hNonzero
  have hQ : ((splitPoly a x).comp (X + C (x l))).comp (C ρ * X) =
      C (a * ρ ^ (m + 1) * ∏ k ∈ Uᶜ, (x l - x k)) * (geomProduct * PB) := by
    have h1 : ((splitPoly a x).comp (X + C (x l))).comp (C ρ * X) =
        C a * ∏ k, (C ρ * X + C (x l - x k)) := by
      simp only [splitPoly, mul_comp, prod_comp, sub_comp, add_comp, X_comp, C_comp]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [C_sub]
      ring
    have h2 : ∏ k ∈ U, (C ρ * X + C (x l - x k)) = C (ρ ^ (m + 1)) * geomProduct := by
      rw [hA3, C_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hρ]
    have h3 : ∏ k ∈ Uᶜ, (C ρ * X + C (x l - x k)) = C (∏ k ∈ Uᶜ, (x l - x k)) * PB := by
      rw [hBControl, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (hNonzero k hk)]
      ring
    rw [h1, ← Finset.prod_mul_prod_compl U, h2, h3, C_mul, C_mul]
    ring
  have hP : (geomProduct * PB).coeff m = splitPolyHasseDerivEval a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) := by
    have h := congrArg (fun p => p.coeff m) hQ
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
    rw [← taylor_apply, taylor_coeff] at h
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha hρ) hProdBound)]
    apply mul_right_cancel₀ (pow_ne_zero m hρ)
    rw [splitPolyHasseDerivEval, h]
    ring
  rw [hMapEq12, hP, hA]

end RootProductDifferentialCongruence

open RootProductDifferentialCongruence in
theorem root_product_differential_congruence : RootProductDifferentialCongruence := by
  intro Ω _ _ O n m a ρ x U l ha hρ hU hcard η
  refine ⟨?_, fun D hLogDerivRho hLogDerivDiff => ?_⟩
  · obtain ⟨e, he, hη⟩ := root_product_error_mem_ideal O 0 ha hρ hU hcard (by simp) (by simp)
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.1
  · obtain ⟨e, he, hη⟩ := root_product_error_mem_ideal O D ha hρ hU hcard hLogDerivRho hLogDerivDiff
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.2

end ArithmeticCore.V.AtlasAssembly
