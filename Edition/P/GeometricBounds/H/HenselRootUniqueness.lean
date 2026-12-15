/- Reading edition
Provides Hensel lifting of simple roots over adically complete rings and proves two zeros
agreeing off one coordinate coincide when the partial derivative is a unit and they differ
by a Jacobson radical element.
-/

import Mathlib

noncomputable section

open Polynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.LaurentBranchProperties.HenselUniqueness

theorem hensel_root_exists {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have hDerivativeUnit : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have hMemRadical : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp hMemRadical _)
  set newton_power_sum_recurrence : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with hRewrite26
  have move : ∀ b, newton_power_sum_recurrence b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [hRewrite26]; ring
  have hStep39 : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      newton_power_sum_recurrence b - b ∈ I ^ (n + 1) ∧ f.eval (newton_power_sum_recurrence b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have hStep17 : newton_power_sum_recurrence b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨hStep17, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (newton_power_sum_recurrence b - b)
    have hLin2 : f.eval b + f.derivative.eval b * (newton_power_sum_recurrence b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (hDerivativeUnit b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, hLin2, zero_add] at hr
    rw [hr]
    have hsq : (newton_power_sum_recurrence b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow hStep17 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => newton_power_sum_recurrence^[n] a₀ with hseq
  have hSeqSucc2 : ∀ n, seq (n + 1) = newton_power_sum_recurrence (seq n) := fun n => Function.iterate_succ_apply' newton_power_sum_recurrence n a₀
  have bounds2 : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨hDist8, hVal2⟩ := hStep39 n (seq n) ih.1 ih.2
      rw [hSeqSucc2]
      refine ⟨?_, hVal2⟩
      have hsum : newton_power_sum_recurrence (seq n) - a₀ = (newton_power_sum_recurrence (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero hDist8) ih.1
  have hPowSmulTop : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hCauchy3 : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, hPowSmulTop]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hAuxBound6 ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (newton_power_sum_recurrence (seq k) - seq k) := by
        rw [hSeqSucc2]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (hStep39 k (seq k) (bounds2 k).1 (bounds2 k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq hCauchy3
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, hPowSmulTop] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, hPowSmulTop]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have hIdentity : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [hIdentity]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (bounds2 n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (bounds2 1).1 (by simpa using close 1)

theorem derivative_aeval_line {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) :
    derivative (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G) =
      MvPolynomial.aeval (fun j => if j = k then X else C (v j)) (MvPolynomial.pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : n = k
    · subst h
      simp
      ring
    · simp [h, mul_comm]

theorem eval_aeval_line2 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) (a : A) :
    (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G).eval a =
      MvPolynomial.aeval (Function.update v k a) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    by_cases h : n = k
    · subst h
      simp
    · simp [h]

theorem eq_of_common_zero_unit_pderiv {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (hWitness : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, eval_aeval_line2, eval_aeval_line2, ← hw', hw, Function.update_eq_self,
    hWitness, ← hf, derivative_aeval_line, eval_aeval_line2, Function.update_eq_self, zero_add] at hc
  obtain ⟨u, hu'⟩ := hu
  have hunit : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hd) (↑u⁻¹ * c)
    have : MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k) =
        ↑u * ((w k - v k) * (↑u⁻¹ * c) + 1) := by
      rw [← hu']
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (↑u : A) (w k - v k), mul_assoc, ← mul_assoc (↑u : A),
        Units.mul_inv, one_mul]
      ring
    rw [this]
    exact u.isUnit.mul h1
  have hZeroTerm : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp hZeroTerm).symm
  · rw [Function.update_of_ne h, hvw j h]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.LaurentBranchProperties.HenselUniqueness
