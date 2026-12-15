/- Reading edition
Defines integral bivariate polynomials and the X-partial derivative, proving linearity,
Leibniz rule, commutation with Y-derivative, closure properties and the chain rule for
derivations.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.PlaneChartConstruction
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def bivariatePolynomialSubring (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem mem_coeffRing_iff : p ∈ bivariatePolynomialSubring R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem coeff_partial_x (n : ℕ) : (coeffDerivative5 p).coeff n = derivative (p.coeff n) := by
  rw [coeffDerivative5, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem partial_x_add2 : coeffDerivative5 (p + q) = coeffDerivative5 p + coeffDerivative5 q := by ext1; simp [coeff_partial_x]

theorem partial_x_sub : coeffDerivative5 (p - q) = coeffDerivative5 p - coeffDerivative5 q := by ext1; simp [coeff_partial_x]

theorem partial_x_mul : coeffDerivative5 (p * q) = coeffDerivative5 p * q + p * coeffDerivative5 q := by
  ext1; simp [coeff_partial_x, coeff_mul, Finset.sum_add_distrib]

theorem partial_x_c (a : K[X]) : coeffDerivative5 (C a) = C (derivative a) := by
  ext1 n; rw [coeff_partial_x, coeff_C, coeff_C]; split_ifs <;> simp

theorem partialX_Y2 : coeffDerivative5 (Y : K[X][Y]) = 0 := by
  ext1 n; rw [coeff_partial_x, coeff_X]; split_ifs <;> simp

theorem derivative_partialX_comm : derivative (coeffDerivative5 p) = coeffDerivative5 (derivative p) := by
  ext1 n; simp [coeff_partial_x, coeff_derivative]

theorem partial_x_mem (h : p ∈ bivariatePolynomialSubring R) : coeffDerivative5 p ∈ bivariatePolynomialSubring R := mem_coeffRing_iff.2 fun i j => by
  rw [coeff_partial_x, coeff_derivative]
  exact mul_mem (mem_coeffRing_iff.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem derivative_mem (h : p ∈ bivariatePolynomialSubring R) : derivative p ∈ bivariatePolynomialSubring R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem hessian_det_mem (h : p ∈ bivariatePolynomialSubring R) : hessianDet p ∈ bivariatePolynomialSubring R :=
  sub_mem (mul_mem (partial_x_mem (partial_x_mem h)) (derivative_mem (derivative_mem h))) (pow_mem (partial_x_mem (derivative_mem h)) _)

theorem C_C_mem_coeffRing {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ bivariatePolynomialSubring R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem c_x_mem : (C X : K[X][Y]) ∈ bivariatePolynomialSubring R := ⟨C X, by simp⟩

theorem Y_mem_coeffRing : (Y : K[X][Y]) ∈ bivariatePolynomialSubring R := ⟨Y, by simp⟩

theorem mem_of_monic_mul_mem (hG : G ∈ bivariatePolynomialSubring R) (m : G.Monic) (h : G * q ∈ bivariatePolynomialSubring R) : q ∈ bivariatePolynomialSubring R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem aeval_aeval_mem_gen (h : p ∈ bivariatePolynomialSubring R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using algebraMap_mem_gen a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (algebraMap_mem_gen a.2) (pow_mem (mem_gen_of_mem (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (mem_gen_of_mem (by simp))

theorem exists_aeval_aeval_eq_of_mem_gen {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ bivariatePolynomialSubring R, aevalAeval f z p = y := by
  refine (gen_le_iff (C := (bivariatePolynomialSubring R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, C_C_mem_coeffRing ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, c_x_mem, by simp⟩
    · exact ⟨_, Y_mem_coeffRing, by simp⟩

theorem derivation_aeval_aeval2 (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (coeffDerivative5 p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [partial_x_c]
  | add a b ha hb => simp only [map_add, partial_x_add2, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, partial_x_mul (q := Y), derivative_mul (g := Y), partialX_Y2]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end ArithmeticCore.Pipeline.PlaneChartConstruction
