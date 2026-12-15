/- Reading edition
Analyzes coefficients of a primitive polynomial relation of minimal degree to rule out
Riccati solutions and deduce covariant frame nonsingularity from transport entry
vanishing.
-/

import Mathlib
import P.AdditionalResults.R.RiccatiPolynomialDifferentiation
import P.AdditionalResults.C.CovariantFrameAndRiccatiReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.CovariantFrameCriterion

open Polynomial

noncomputable section

section Coeff

variable {ackermannBound2 : Type} [Field ackermannBound2]

theorem coeff_X_sq_mul_derivative (G : (ackermannBound2[X])[X]) (i : ℕ) :
    ((X : (ackermannBound2[X])[X]) ^ 2 * derivative G).coeff i = ((i : ackermannBound2[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem coeff_twisted_derivative (G : (ackermannBound2[X])[X]) (i : ℕ) :
    (picardFuchsOperator G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : ackermannBound2[X]) + 1)) - ((i : ackermannBound2[X]) - 1) * (X * G).coeff i := by
  rw [picardFuchsOperator, coeff_sub, coeff_C_mul, coeff_coefficient_derivative, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    coeff_X_sq_mul_derivative]
  ring

theorem coeff_linear_factor_mul2 (G : (ackermannBound2[X])[X]) (b c : ackermannBound2[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section consistentBlockSum

variable {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

theorem twisted_derivative_of_minimal_relation (l r : K) (G : (ackermannBound2[X])[X]) (hG : G ≠ 0) (hEventually25 : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (hMinimal12 : ∀ H : (ackermannBound2[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : ackermannBound2[X], C c ∣ G → IsUnit c) (hL : ev l r (picardFuchsOperator G) = 0) :
    ∃ b : ackermannBound2[X], picardFuchsOperator G = (C b - C (G.natDegree : ackermannBound2[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := picardFuchsOperator G + C (m : ackermannBound2[X]) * X * G with hH
  have hCoeffZero : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, coeff_twisted_derivative, show C (m : ackermannBound2[X]) * X * G = C (m : ackermannBound2[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have hDegLe : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr hCoeffZero
  have hEvZero : ev l r H = 0 := by
    rw [hH, ev_add, ev_mul, ev_mul, hL, hEventually25]; simp
  set H' := C g * H - C (H.coeff m) * G with hHDef9
  have hEvalZero15 : ev l r H' = 0 := by
    rw [hHDef9, ev_substitution, ev_mul, ev_mul, hEvZero, hEventually25]; simp
  have hCoeffZeroH : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [hHDef9, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases hMapAux4 : i = m
    · subst hMapAux4
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [hCoeffZero i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have hHPrimeZero : H' = 0 := hMinimal12 H' hEvalZero15 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr hCoeffZeroH
    omega)
  have hDvd : C g ∣ C (H.coeff m) * G := ⟨H, by rw [hHDef9, sub_eq_zero] at hHPrimeZero; rw [hHPrimeZero]⟩
  obtain ⟨b, hb⟩ := dvd_of_C_dvd_C_mul_primitive G hprim g hg0 (H.coeff m) hDvd
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [hHDef9, sub_eq_zero] at hHPrimeZero; rw [hHPrimeZero, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end consistentBlockSum

section Pure

variable {ackermannBound2 : Type} [Field ackermannBound2]

theorem coeff_succ_two_mul_X_mul_derivative (p : ackermannBound2[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : ackermannBound2) * p.coeff n - ((n : ackermannBound2) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : ackermannBound2[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem coeff_zero_scaled_derivative (p : ackermannBound2[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem finiteness_statement_holds (q : ackermannBound2[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem coeff_zero_X_sq_sub_X_mul (q : ackermannBound2[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (ackermannBound2[X])[X]) (b : ackermannBound2[X])

theorem coeff_operator_eigen_eq (hDeriv21 : picardFuchsOperator G = (C b - C (G.natDegree : ackermannBound2[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : ackermannBound2) + 1) * G.coeff (i + 1))
      - C ((i : ackermannBound2) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : ackermannBound2) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) hDeriv21
  simp only [coeff_twisted_derivative, coeff_linear_factor_mul2] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem cofactor_vanishes_at_zero_or_one (hprim : ∀ c : ackermannBound2[X], C c ∣ G → IsUnit c)
    (hDeriv21 : picardFuchsOperator G = (C b - C (G.natDegree : ackermannBound2[X]) * X) * G) (c : ackermannBound2) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra hEvalZero34
    simp only [not_exists, not_not] at hEvalZero34
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (hEvalZero34 i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, hBelowZero⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact hBelowZero j' (by omega)
  have h := congrArg (eval c) (coeff_operator_eigen_eq G b hDeriv21 j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : ackermannBound2) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : ackermannBound2) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section Evaluation2

variable {ackermannBound2 : Type} [Field ackermannBound2] (G : (ackermannBound2[X])[X])

theorem exists_max_weighted_degree_coeff (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, hkReal⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, hkReal.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem coeff_X_mul_above_total_degree (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem eq_zero_of_eigen_eval_zero_eval_one (b : ackermannBound2[X]) (hDeriv21 : picardFuchsOperator G = (C b - C (G.natDegree : ackermannBound2[X]) * X) * G) (hG : G ≠ 0)
    (hb0 : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at hb0 hb1 hb
    simp at hb0 hb1
    rw [hb0, add_zero] at hb1
    apply hb; rw [hb0, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, hkReal⟩ := exists_max_weighted_degree_coeff G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (coeff_operator_eigen_eq G b hDeriv21 i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases hPowDvdPow : d = 0
    · rw [eq_C_of_natDegree_eq_zero hPowDvdPow]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : ackermannBound2[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have e3 := natDegree_mul_le (p := (2 * X * (X - 1) : ackermannBound2[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : ackermannBound2) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : ackermannBound2[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : ackermannBound2) + 1) (G.coeff (i₀ + 1))
      have e3 := natDegree_mul_le (p := (X ^ 2 - X : ackermannBound2[X])) (q := C ((i₀ : ackermannBound2) + 1) * G.coeff (i₀ + 1))
      have eventually_chart_bound := hk (i₀ + 1) hz
      omega
  have hCoeffVanish := coeff_X_mul_above_total_degree G k hk i₀ (b.natDegree + d) (by omega)
  have hLeadCoeff : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, hCoeffVanish, hLeadCoeff] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end Evaluation2

section Top

variable {ackermannBound2 : Type} [Field ackermannBound2] [CharZero ackermannBound2] (G : (ackermannBound2[X])[X])

theorem no_positive_degree_zero_cofactor_case (hDeriv21 : picardFuchsOperator G = (C 0 - C (G.natDegree : ackermannBound2[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, hkReal⟩ := exists_max_weighted_degree_coeff G hG
  set m := G.natDegree with hm
  have hCoeffHigh : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have hmLeK : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have hDerivEq : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : ackermannBound2) + 1) * G.coeff (i + 1))
      - C ((i : ackermannBound2) - 1) * (X * G).coeff i + C (m : ackermannBound2) * (X * G).coeff i = 0 := by
    intro i; linear_combination coeff_operator_eigen_eq G 0 hDeriv21 i
  set a : ℕ → ackermannBound2 := fun i => (G.coeff i).coeff (k - i) with ha
  have hCoeffZeroAbove : ∀ j, k < j → a j = 0 := fun j hj => hCoeffHigh j (k - j) (by omega)
  have hXC : ∀ (c : ackermannBound2) (p : ackermannBound2[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have hShiftCoeff : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (hCoeffZeroAbove i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have hFirstRecurrence : 2 * (k : ackermannBound2) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (hDerivEq 0)
    simp only [coeff_add, coeff_sub, coeff_zero, coeff_succ_two_mul_X_mul_derivative, finiteness_statement_holds, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := hShiftCoeff 1
    rw [hCoeffHigh 0 (k + 1) (by omega), hCoeffHigh (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have hRecurrence : ∀ j, 2 * ((k : ackermannBound2) - j - 1) * a (j + 1) - ((j : ackermannBound2) + 2) * a (j + 2)
      + ((m : ackermannBound2) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [hCoeffZeroAbove j hjk, hCoeffZeroAbove (j + 1) (by omega), hCoeffZeroAbove (j + 2) (by omega)]; ring
    by_cases hjk2 : j = k
    · subst hjk2
      have h := congrArg (fun p => p.coeff 0) (hDerivEq (j + 1))
      simp only [coeff_add, coeff_sub, coeff_zero_scaled_derivative, coeff_zero_X_sq_sub_X_mul, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [hCoeffZeroAbove (j + 1) (by omega), hCoeffZeroAbove (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (hDerivEq (j + 1))
    simp only [coeff_add, coeff_sub, coeff_succ_two_mul_X_mul_derivative, finiteness_statement_holds, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact hShiftCoeff (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have e3 : (G.coeff (j + 1)).coeff (n + 1) = 0 := hCoeffHigh _ _ (by omega)
    have eventually_chart_bound : (G.coeff (j + 1 + 1)).coeff n = 0 := hCoeffHigh _ _ (by omega)
    have hGCoeff : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, e3, eventually_chart_bound, hGCoeff] at h
    have hn' : (n : ackermannBound2) = (k : ackermannBound2) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : ackermannBound2[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with hADef
  have hACoeff : ∀ j, A.coeff j = a j := by
    intro j
    simp only [hADef, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [hCoeffZeroAbove j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : ackermannBound2)) + C (m : ackermannBound2) * X) * A := by
    have e : (X + C (1 : ackermannBound2)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, hACoeff]
      linear_combination -hFirstRecurrence
    · simp [coeff_X_pow_mul', coeff_derivative, hACoeff, coeff_X_mul]
      linear_combination -(hRecurrence 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, hACoeff, coeff_X_mul]
      have := hRecurrence (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have hANeZero : A ≠ 0 := by
    intro h0
    have := hACoeff i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine no_polynomial_shifted_square_ode A hANeZero (2 * (k : ackermannBound2)) (m : ackermannBound2) hA ?_
  have e : (2 * (k : ackermannBound2) - m) = ((2 * k - m : ℕ) : ackermannBound2) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem no_riccati_solution : NoRiccatiSolution := by
  intro ackermannBound2 K _ _ _ _ s hsProp l hS r hrProp
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := transcendental_of_deriv_ne_zero2 hsProp l hdl
  have hinj : Function.Injective (aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K) := transcendental_iff_injective.mp hl
  obtain ⟨annihPoly, hGNeZero, hEvalZero⟩ := exists_ne_zero_ev_eq_zero_of_algebraic l r hl (algebraic_over_transcendental_adjoin s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (ackermannBound2[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, annihPoly, hGNeZero, hEvalZero, rfl⟩
  have hExistsMinimal : ∃ d, ∃ G : (ackermannBound2[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, hEventually25, hm⟩, hd⟩ := Nat.find_spec hExistsMinimal
  have hMinimal12 : ∀ H : (ackermannBound2[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra hHMem5
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, hHMem5, hH, rfl⟩
  have hprim : ∀ c : ackermannBound2[X], C c ∣ G → IsUnit c := by
    rintro c ⟨factorPoly, hGEq⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at hGEq; exact hG hGEq
    have hFactorNeZero : factorPoly ≠ 0 := by rintro rfl; simp at hGEq; exact hG hGEq
    have hFactorEval : ev l r factorPoly = 0 := by
      rw [hGEq, ev_mul, ev_C8] at hEventually25
      exact (mul_eq_zero.mp hEventually25).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have hFactorDegree : factorPoly.natDegree = Nat.find hex := by rw [← hm, hGEq, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + factorPoly.leadingCoeff.natDegree := by
      rw [hGEq, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr hFactorNeZero)]
    have h1 := Nat.find_min' hExistsMinimal ⟨factorPoly, ⟨hFactorNeZero, hFactorEval, hFactorDegree⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have hGDegreeZero : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hGDegreeZero, ev_C8] at hEventually25
    have : G.coeff 0 = 0 := hinj (by rw [hEventually25, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero hGDegreeZero, this, map_zero])
  have hL := ev_twisted_derivative_eq_zero hsProp l r hdl hrProp G hEventually25
  obtain ⟨b, hb⟩ := twisted_derivative_of_minimal_relation l r G hG hEventually25 hm1 hMinimal12 hprim hL
  have hb0 := cofactor_vanishes_at_zero_or_one G b hprim hb 0 (by ring)
  have hb1 := cofactor_vanishes_at_zero_or_one G b hprim hb 1 (by ring)
  have hbz := eq_zero_of_eigen_eval_zero_eval_one G b hb hG hb0 hb1
  rw [hbz] at hb
  exact no_positive_degree_zero_cofactor_case G hb hG hm1

theorem frame_det_ne_zero_of_transport_entry (hM2 : ConjugationEstimates) : hCubeMul := frame_det_ne_zero_of_no_riccati hM2 no_riccati_solution

end Main

end

end CyclicIsogenyBounds.M.CovariantFrameCriterion
