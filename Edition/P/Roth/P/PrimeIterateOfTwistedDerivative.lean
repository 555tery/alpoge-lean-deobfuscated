/- Reading edition
Proves that the pth iterate of the twisted derivative equals the ordinary auxiliary
derivative multiplied by bX1ᵖ by checking the derivation law and polynomial generators.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

namespace TwistedDerivativePrimeIterate

theorem iterate_succ_apply_outer {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem iterate_succ_apply_inner {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem iterate_add2 {R : Type*} [CommRing R] (d : R → R) (hAddRelation : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_outer, ih, hAddRelation, iterate_succ_apply_outer, iterate_succ_apply_outer]

theorem iterate_mul_leibniz {R : Type*} [CommRing R] (d : R → R) (hAddRelation : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • (d^[ij.1] x * d^[ij.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d hAddRelation) F s
  have hSmulCompat : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d hAddRelation) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (iterate_succ_apply_outer d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, iterate_succ_apply_outer, ih, hsum]
    simp only [hSmulCompat, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun ij hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem prime_iterate_leibniz {R : Type*} [CommRing R] (d : R → R) (hAddRelation : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [iterate_mul_leibniz d hAddRelation hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij hNonzero
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at hNonzero
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def coefficientPartial (f : AuxiliaryPolynomial2 p) : AuxiliaryPolynomial2 p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem coefficient_partial_coeff (f : AuxiliaryPolynomial2 p) (n : ℕ) : (coefficientPartial p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [coefficientPartial, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem coefficient_partial_add (f g : AuxiliaryPolynomial2 p) : coefficientPartial p (f + g) =
    coefficientPartial p f + coefficientPartial p g := by
  ext n
  simp only [coefficient_partial_coeff, Polynomial.coeff_add, map_add]

theorem coefficient_partial_mul (f g : AuxiliaryPolynomial2 p) :
    coefficientPartial p (f * g) = coefficientPartial p f * g + f * coefficientPartial p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coefficient_partial_coeff, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem coefficient_partial_C (q : BivariatePolynomial p) : coefficientPartial p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [coefficient_partial_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem coefficient_partial_X : coefficientPartial p (Polynomial.X : AuxiliaryPolynomial2 p) = 0 := by
  ext n
  rw [coefficient_partial_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem twisted_derivative_eq (f : AuxiliaryPolynomial2 p) : twistedDerivative p b f =
    coefficientPartial p f - Polynomial.C (C (b : ResidueFieldClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem twisted_derivative_add (f g : AuxiliaryPolynomial2 p) : twistedDerivative p b (f + g) =
    twistedDerivative p b f + twistedDerivative p b g := by
  rw [twisted_derivative_eq, twisted_derivative_eq, twisted_derivative_eq, coefficient_partial_add, Polynomial.derivative_add]
  ring

theorem twisted_derivative_mul2 (f g : AuxiliaryPolynomial2 p) : twistedDerivative p b (f * g) =
    twistedDerivative p b f * g + f * twistedDerivative p b g := by
  rw [twisted_derivative_eq, twisted_derivative_eq, twisted_derivative_eq, coefficient_partial_mul, Polynomial.derivative_mul]
  ring

theorem twisted_derivative_const (q : BivariatePolynomial p) : twistedDerivative p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [twisted_derivative_eq, coefficient_partial_C, Polynomial.derivative_C, mul_zero, sub_zero]

theorem twisted_derivative_X : twistedDerivative p b Polynomial.X = -Polynomial.C (C (b : ResidueFieldClosure p) *
    X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [twisted_derivative_eq, coefficient_partial_X, Polynomial.derivative_X, mul_one, zero_sub]

theorem iterate_twisted_derivative_C (n : ℕ) (q : BivariatePolynomial p) :
    (twistedDerivative p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply_outer, ih, twisted_derivative_const, iterate_succ_apply_outer]

theorem iterate_pderiv_mul_of_left_zero (c q : BivariatePolynomial p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_outer, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      iterate_succ_apply_outer]

theorem pderiv_X_zero_pow_succ (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : BivariatePolynomial p) =
    ((m : BivariatePolynomial p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem iterate_pderiv_X_pow_eq_factorial (m : ℕ) :
    (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[m] (X 0 ^ m) =
        (m.factorial : BivariatePolynomial p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply_inner, pderiv_X_zero_pow_succ, iterate_pderiv_mul_of_left_zero p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem pderiv_pderiv_X_eq_zero (i : Fin 2) : pderiv 0 (pderiv 0 (X i : BivariatePolynomial p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem prime_iterate_of_second_pderiv_zero (q : BivariatePolynomial p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (ResidueFieldClosure p) (BivariatePolynomial p) (BivariatePolynomial p)))^[n +
      1 + 1] q = 0 := fun n => by
    rw [iterate_succ_apply_inner, iterate_succ_apply_inner, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem factorial_prime_sub_one_eq_neg_one : (((p - 1).factorial : ℕ) : BivariatePolynomial p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : ResidueFieldClosure p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (ResidueFieldClosure p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : BivariatePolynomial p) = C (((p - 1).factorial : ℕ) : ResidueFieldClosure p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem prime_choose_smul_eq_zero (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : AuxiliaryPolynomial2 p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : ResidueFieldClosure p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (ResidueFieldClosure p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : AuxiliaryPolynomial2 p) = Polynomial.C (C ((p.choose k : ℕ) : ResidueFieldClosure p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem prime_iterate_twisted_add (x y : AuxiliaryPolynomial2 p) :
    (twistedDerivative p b)^[p] (x + y) = (twistedDerivative p b)^[p] x + (twistedDerivative p b)^[p] y :=
  iterate_add2 (twistedDerivative p b) (twisted_derivative_add p b) p x y

theorem prime_iterate_twisted_mul (x y : AuxiliaryPolynomial2 p) :
    (twistedDerivative p b)^[p] (x * y) = (twistedDerivative p b)^[p] x * y + x * (twistedDerivative p b)^[p] y :=
  prime_iterate_leibniz (twistedDerivative p b) (twisted_derivative_add p b) (twisted_derivative_mul2 p b) p Fact.out
      (prime_choose_smul_eq_zero p) x y

theorem prime_iterate_twisted_C (q : BivariatePolynomial p) : (twistedDerivative p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [iterate_twisted_derivative_C, prime_iterate_of_second_pderiv_zero p _ (by simp), map_zero]
  next hFirstProduct hSecondProduct h1 h2 => rw [map_add Polynomial.C hFirstProduct hSecondProduct,
      prime_iterate_twisted_add, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), prime_iterate_twisted_mul, h, iterate_twisted_derivative_C,
      prime_iterate_of_second_pderiv_zero p _ (pderiv_pderiv_X_eq_zero p i), map_zero, zero_mul, mul_zero, add_zero]

theorem prime_iterate_twisted_X : (twistedDerivative p b)^[p] Polynomial.X = Polynomial.C (C (b : ResidueFieldClosure p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := iterate_succ_apply_inner (twistedDerivative p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : ResidueFieldClosure p) * X 1 ^ p) : BivariatePolynomial p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, twisted_derivative_X, ← Polynomial.C_neg, iterate_twisted_derivative_C, ← neg_mul, iterate_pderiv_mul_of_left_zero p _ _ hc,
    iterate_pderiv_X_pow_eq_factorial, factorial_prime_sub_one_eq_neg_one, mul_neg_one, neg_neg]

theorem prime_iterate_twisted_X_pow (n : ℕ) : (twistedDerivative p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : ResidueFieldClosure p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : AuxiliaryPolynomial2 p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, prime_iterate_twisted_C]
  | succ n ih =>
    rw [pow_succ, prime_iterate_twisted_mul, ih, prime_iterate_twisted_X, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end TwistedDerivativePrimeIterate

theorem twisted_derivative_prime_iterate : TwistedDerivativePrimeIterate := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [TwistedDerivativePrimeIterate.prime_iterate_twisted_add, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, TwistedDerivativePrimeIterate.prime_iterate_twisted_mul,
        TwistedDerivativePrimeIterate.prime_iterate_twisted_C,
      TwistedDerivativePrimeIterate.prime_iterate_twisted_X_pow, Polynomial.derivative_C_mul]
    ring

end ArithmeticCore.Roth2.MonicPolynomialData
