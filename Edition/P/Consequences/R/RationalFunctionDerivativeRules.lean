/- Reading edition
Establishes the quotient rule for arbitrary polynomial presentations of rational functions
and derives linearity, product, power, finite sum and polynomial chain rules.
-/

module
public import P.Consequences.V.VeluIsogenyDifferentialIdentities

@[expose] public section

namespace ArithmeticResults

open scoped Polynomial

variable {L : Type} [Field L]

private lemma polynomial_map_ne_zero {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma mul_map_denom_eq_map_num (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (polynomial_map_ne_zero r.denom_ne_zero)] at h
  exact h.symm

theorem rat_func_derivative_poly_div (P Q : L[X]) (hQ : Q ≠ 0) :
    ratFuncDerivative3 (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := polynomial_map_ne_zero hQ
  have hd' := polynomial_map_ne_zero r.denom_ne_zero
  have hm := mul_map_denom_eq_map_num r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have hKey7 : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) hKey7
  simp only [map_mul, map_add] at e1 e2
  unfold ratFuncDerivative3
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem rat_func_derivative_of_eq_poly_div {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    ratFuncDerivative3 r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact rat_func_derivative_poly_div P Q hQ

theorem rat_func_derivative_map_poly (P : L[X]) :
    ratFuncDerivative3 (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [rat_func_derivative_of_eq_poly_div (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem rat_func_derivative_C (c : L) : ratFuncDerivative3 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, rat_func_derivative_map_poly]
  simp

theorem rat_func_derivative_X : ratFuncDerivative3 (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, rat_func_derivative_map_poly]
  simp

theorem rat_func_derivative_zero : ratFuncDerivative3 (0 : RatFunc L) = 0 := by
  have h := rat_func_derivative_map_poly (0 : L[X])
  simpa using h

theorem rat_func_derivative_map_scalar (c : L) :
    ratFuncDerivative3 (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, rat_func_derivative_map_poly]
  simp

private lemma eq_map_num_div_map_denom (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem rat_func_derivative_add2 (r s : RatFunc L) :
    ratFuncDerivative3 (r + s) = ratFuncDerivative3 r + ratFuncDerivative3 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := polynomial_map_ne_zero h1
  have a2 := polynomial_map_ne_zero h2
  have hr := mul_map_denom_eq_map_num r
  have hs := mul_map_denom_eq_map_num s
  rw [rat_func_derivative_of_eq_poly_div h1 (eq_map_num_div_map_denom r), rat_func_derivative_of_eq_poly_div h2
      (eq_map_num_div_map_denom s),
    rat_func_derivative_of_eq_poly_div (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (polynomial_map_ne_zero (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem rat_func_derivative_mul2 (r s : RatFunc L) :
    ratFuncDerivative3 (r * s) = ratFuncDerivative3 r * s + r * ratFuncDerivative3 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := polynomial_map_ne_zero h1
  have a2 := polynomial_map_ne_zero h2
  have hr := mul_map_denom_eq_map_num r
  have hs := mul_map_denom_eq_map_num s
  have invLogPow := eq_map_num_div_map_denom r
  have hNegS := eq_map_num_div_map_denom s
  rw [rat_func_derivative_of_eq_poly_div h1 invLogPow, rat_func_derivative_of_eq_poly_div h2 hNegS,
    rat_func_derivative_of_eq_poly_div (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (polynomial_map_ne_zero (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear invLogPow hNegS
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem rat_func_derivative_C_mul (c : L) (r : RatFunc L) :
    ratFuncDerivative3 (RatFunc.C c * r) = RatFunc.C c * ratFuncDerivative3 r := by
  rw [rat_func_derivative_mul2, rat_func_derivative_C, zero_mul, zero_add]

theorem rat_func_derivative_neg (r : RatFunc L) : ratFuncDerivative3 (-r) = -ratFuncDerivative3 r := by
  have h := rat_func_derivative_add2 r (-r)
  rw [add_neg_cancel, rat_func_derivative_zero] at h
  linear_combination -h

theorem rat_func_derivative_sub (r s : RatFunc L) :
    ratFuncDerivative3 (r - s) = ratFuncDerivative3 r - ratFuncDerivative3 s := by
  rw [sub_eq_add_neg, rat_func_derivative_add2, rat_func_derivative_neg, ← sub_eq_add_neg]

theorem rat_func_derivative_sum {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    ratFuncDerivative3 (∑ i ∈ s, f i) = ∑ i ∈ s, ratFuncDerivative3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, rat_func_derivative_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rat_func_derivative_add2, ih]

theorem rat_func_derivative_pow (r : RatFunc L) (n : ℕ) :
    ratFuncDerivative3 (r ^ n) = n * r ^ (n - 1) * ratFuncDerivative3 r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), rat_func_derivative_map_poly]
    simp
  | succ n ih =>
    rw [pow_succ, rat_func_derivative_mul2, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem rat_func_derivative_aeval (I : RatFunc L) (P : L[X]) :
    ratFuncDerivative3 (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * ratFuncDerivative3 I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, rat_func_derivative_add2, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      rat_func_derivative_mul2, rat_func_derivative_pow, rat_func_derivative_map_scalar]
    simp only [map_mul, map_natCast]
    ring

theorem rat_func_derivative_div2 (r s : RatFunc L) (hs : s ≠ 0) :
    ratFuncDerivative3 (r / s) = (ratFuncDerivative3 r * s - r * ratFuncDerivative3 s) / s ^ 2 := by
  have h := rat_func_derivative_mul2 (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - ratFuncDerivative3 s * hc

end ArithmeticResults
