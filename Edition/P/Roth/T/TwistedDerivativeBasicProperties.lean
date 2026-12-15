/- Reading edition
Computes coefficients of the twisted derivative on polynomials over the bivariate ring mod
p and proves additivity, the Leibniz rule, degree monotonicity and a weight drop by a.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_sum_monomial_pderiv (f : AuxiliaryPolynomial2 p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem twisted_derivative_coeff (b : ℕ) (f : AuxiliaryPolynomial2 p) (n : ℕ) :
    (twistedDerivative p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : ResidueFieldClosure p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : BivariatePolynomial p) + 1)) := by
  rw [twistedDerivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, coeff_sum_monomial_pderiv]

theorem twisted_derivative_add2 (b : ℕ) (f g : AuxiliaryPolynomial2 p) : twistedDerivative p b (f + g) = twistedDerivative p b f + twistedDerivative p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [twisted_derivative_coeff, Polynomial.coeff_add, map_add]
  ring

theorem twisted_derivative_mul (b : ℕ) (f g : AuxiliaryPolynomial2 p) : twistedDerivative p b (f * g) = twistedDerivative p b f * g + f * twistedDerivative p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coeff_sum_monomial_pderiv, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [twistedDerivative]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem twisted_derivative_natDegree_le (b : ℕ) (f : AuxiliaryPolynomial2 p) : (twistedDerivative p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [twisted_derivative_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem pderiv_isWeightedHomogeneous2 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem pderiv_eq_zero_of_degree_lt {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem twisted_derivative_lowers_weight {a b E : ℕ} {f : AuxiliaryPolynomial2 p} (hf : IsWeightedHomogeneousInAuxiliary p a b E f) : IsWeightedHomogeneousInAuxiliary p a b (E - a) (twistedDerivative p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : ArithmeticCore.Roth2.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [twisted_derivative_coeff]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (E - a - p * (a + b) * j) := by
      have := pderiv_isWeightedHomogeneous2 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : ResidueFieldClosure p) * X 1 ^ p * X 0 ^ (p - 1) : BivariatePolynomial p).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) (b : ResidueFieldClosure p)).mul
          ((isWeightedHomogeneous_X (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) 0).pow (p - 1))
        simpa [ArithmeticCore.Roth2.wt, smul_eq_mul] using this
      have hn : ((j : BivariatePolynomial p) + 1) = C ((j : ResidueFieldClosure p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : BivariatePolynomial p) + 1)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) ((j : ResidueFieldClosure p) + 1))
      have hMulProp := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at hMulProp
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hMulProp))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have hCoeffSucc : f.coeff (j + 1) = 0 := h4 (by omega)
    have hPderivZero : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact pderiv_eq_zero_of_degree_lt h1 0 (by rw [hw0]; omega)
    rw [hPderivZero, hCoeffSucc]
    simp

end

theorem twisted_derivative_properties : TwistedDerivativeLaws := fun _ _ _ b _ f g =>
  ⟨twisted_derivative_lowers_weight, twisted_derivative_natDegree_le b f, twisted_derivative_mul b f g, twisted_derivative_add2 b f g⟩

end ArithmeticCore.Roth2.MonicPolynomialData
