/- Reading edition
Develops derivative rules for expansion, reduction and the Frobenius difference quotient
p·Δ = expand Ψ − Ψᵖ, combining them to compute the twisted derivative on linear
polynomials and auxiliary data.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem int_cast_pow_prime {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem nat_cast_pow_prime {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := int_cast_pow_prime (p := p) (R := R) (n : ℤ)
  simpa using h

theorem pderiv_expand_zero {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem pderiv_map2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem pderiv_pow_prime_eq_zero (i : Fin 2) (f : BivariatePolynomial p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem map_expand_eq_pow_map {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, int_cast_pow_prime]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem prime_mul_frobenius_difference_quotient (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * frobeniusDifferenceQuotient p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, map_expand_eq_pow_map, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [frobeniusDifferenceQuotient, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem pderiv_reduced_frobenius_quotient (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (reducedFrobeniusQuotient p Ψ) = X 0 ^ (p - 1) * pderiv 0 (reducePolynomial p Ψ) ^ p -
        reducePolynomial p Ψ ^ (p - 1) * pderiv 0 (reducePolynomial p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have hDataZ : pderiv 0 (frobeniusDifferenceQuotient p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (prime_mul_frobenius_difference_quotient (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      pderiv_expand_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [reducedFrobeniusQuotient, reducePolynomial, pderiv_map2, hDataZ, map_sub, map_mul, map_pow, map_X, map_expand_eq_pow_map]

theorem twisted_derivative_linear (b : ℕ) (u v : BivariatePolynomial p) :
    twistedDerivative p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : ResidueFieldClosure p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [twistedDerivative, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem reduce_polynomial_isWeightedHomogeneous2 {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Ψ d) :
    (reducePolynomial p Ψ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) d := by
  intro m hm
  rw [reducePolynomial, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem euler_identity_frobenius {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Ψ δ) :
    (a : BivariatePolynomial p) * X 0 ^ p * pderiv 0 (reducePolynomial p Ψ) ^ p + (b : BivariatePolynomial p) *
        X 1 ^ p * pderiv 1 (reducePolynomial p Ψ) ^ p =
      (δ : BivariatePolynomial p) * reducePolynomial p Ψ ^ p := by
  have h := (reduce_polynomial_isWeightedHomogeneous2 (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, ArithmeticCore.Roth2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, nat_cast_pow_prime] at h2
  linear_combination h2

theorem twisted_derivative_formulas : AuxiliaryLinearDerivativeIdentities := by
  intro p _ a b δ Ψ
  have hc := pderiv_reduced_frobenius_quotient (p := p) Ψ
  have hPowBound8 : reducePolynomial p Ψ ^ p = reducePolynomial p Ψ ^ (p - 1) * reducePolynomial p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : BivariatePolynomial p, pderiv 0 (C (b : ResidueFieldClosure p) * X 1 ^ p * f) =
      C (b : ResidueFieldClosure p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_prime_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : BivariatePolynomial p, pderiv 0 (C (a : ResidueFieldClosure p) * X 0 ^ p * f) =
      C (a : ResidueFieldClosure p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_prime_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [firstAuxiliaryLinear, twisted_derivative_linear, pderiv_pow_prime_eq_zero, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : BivariatePolynomial p := C (algebraMap (ZMod p) (ResidueFieldClosure p) l) with hl
    set m' : BivariatePolynomial p := C (algebraMap (ZMod p) (ResidueFieldClosure p) m) with hm
    have hD : directionalAuxiliaryLinear p a b l m Ψ = Polynomial.C (l' * pderiv 0 (reducePolynomial p Ψ) ^ p +
        m' * pderiv 1 (reducePolynomial p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Ψ) -
          m' * (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Ψ)) := by
      simp only [directionalAuxiliaryLinear, firstAuxiliaryLinear, secondAuxiliaryLinear, Polynomial.C_add,
          Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (reducePolynomial p Ψ) ^ p + m' * pderiv 1 (reducePolynomial p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, pderiv_pow_prime_eq_zero, hl, hm, pderiv_C, smul_zero, add_zero]
    have hWitness : pderiv 0 (l' * (C (b : ResidueFieldClosure p) * X 1 ^ p * reducedFrobeniusQuotient p Ψ) -
        m' * (C (a : ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Ψ)) =
        l' * (C (b : ResidueFieldClosure p) * X 1 ^ p * pderiv 0 (reducedFrobeniusQuotient p Ψ)) - m' * (C (a :
            ResidueFieldClosure p) * X 0 ^ p * pderiv 0 (reducedFrobeniusQuotient p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, pderiv_pow_prime_eq_zero, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : ResidueFieldClosure p) * X 0 ^ p * pderiv 0 (reducePolynomial p Ψ) ^ p + C (b :
        ResidueFieldClosure p) * X 1 ^ p * pderiv 1 (reducePolynomial p Ψ) ^ p =
        C (δ : ResidueFieldClosure p) * reducePolynomial p Ψ ^ p := by
      simpa only [map_natCast] using euler_identity_frobenius (p := p) hΨ
    refine ⟨-(l' * (C (b : ResidueFieldClosure p) * X 1 ^ p) * pderiv 0 (reducePolynomial p Ψ)) +
      m' * (C (a : ResidueFieldClosure p) * X 0 ^ p) * pderiv 0 (reducePolynomial p Ψ) - m' * X 0 ^ (p - 1) *
          C (δ : ResidueFieldClosure p) * reducePolynomial p Ψ, ?_⟩
    rw [hD, twisted_derivative_linear, hu, hWitness, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : ResidueFieldClosure p) * hPowBound8

end

end ArithmeticCore.Roth2.MonicPolynomialData
