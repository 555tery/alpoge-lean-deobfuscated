/- Reading edition
Translates rational p-adic order and integer divisibility conditions into valuation
inequalities to derive three local point results from their valuation counterparts.
-/

module
public import P.Consequences.S.ShortCurveNonsingularReductionCriteria

public section

namespace ArithmeticResults

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma padic_valuation_eq_exp_neg_order {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma padic_le_one_iff_nonneg_order (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ isPadicallyIntegral p x := by
  unfold isPadicallyIntegral
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg_order hx, ← exp_zero, exp_le_exp]
    omega

private lemma padic_lt_one_iff_zero_or_pos_order (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ vanishesModuloPrime p x := by
  unfold vanishesModuloPrime
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg_order hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma padic_int_eq_exp_neg_order {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [padic_valuation_eq_exp_neg_order (by exact_mod_cast hm), padicValRat.of_int]

private lemma padic_le_exp_iff_pow_dvd (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [padic_int_eq_exp_neg_order hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma padic_int_le_one (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma padic_int_lt_one_iff_dvd (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma padic_int_eq_one_of_not_dvd {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma padic_two_eq_one (hFifth : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine padic_int_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_three_eq_one (hFifth : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine padic_int_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_point_condition_iff_valuation {A B : ℤ} (P : ShortCurvePoint A B) :
    hasSingularReduction p P ↔
      HasSingularReduction2 (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show isPadicallyIntegral p x ∧ vanishesModuloPrime p y ∧ vanishesModuloPrime p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [padic_le_one_iff_nonneg_order, padic_lt_one_iff_zero_or_pos_order,
      padic_lt_one_iff_zero_or_pos_order]

private lemma dvd_b_of_dvd_discriminant_and_a {A B : ℤ} (hFifth : 5 ≤ p) (hpAux : (p : ℤ) ∣ shortDiscriminantFactor A B)
    (hpAux2 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have hZAux : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub hpAux (dvd_mul_of_dvd_right (dvd_pow hpAux2 three_ne_zero) 4)
  rw [show shortDiscriminantFactor A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold shortDiscriminantFactor; ring] at h
  rcases hZAux.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (hZAux.dvd_of_dvd_pow h)
    omega
  · exact hZAux.dvd_of_dvd_pow h

theorem padic_point_results_of_valuation : ReductionCriteriaOfShortCurve := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp hFifth P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_point_condition_iff_valuation] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_two_eq_one hFifth)
      (padic_three_eq_one hFifth) (padic_int_le_one A)
      (padic_int_le_one B) P Q hP hQ
  · intro A B hD p hp hFifth _ hpAux2 P
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_point_condition_iff_valuation]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_two_eq_one hFifth)
      (padic_three_eq_one hFifth) (padic_int_eq_one_of_not_dvd hpAux2)
      (padic_int_le_one B) (padicValInt p (shortDiscriminantFactor A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((shortDiscriminantFactor A B : ℤ) : ℚ) := by
      simp [shortDiscriminantFactor]
    rw [hcast, padic_int_eq_exp_neg_order hD]
  · intro A B _ p hp hFifth hpAux hpAux2 hReductionBound P
    have : Fact p.Prime := ⟨hp⟩
    rw [padic_point_condition_iff_valuation]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_two_eq_one hFifth)
      (padic_three_eq_one hFifth) ((padic_int_lt_one_iff_dvd A).2 hpAux2)
      ((padic_int_lt_one_iff_dvd B).2 (dvd_b_of_dvd_discriminant_and_a hFifth hpAux hpAux2)) ?_ P
    rintro ⟨hAFour, hSixthIterBound⟩
    exact hReductionBound ⟨(padic_le_exp_iff_pow_dvd A 4).1 hAFour,
      (padic_le_exp_iff_pow_dvd B 6).1 hSixthIterBound⟩

end ArithmeticResults
