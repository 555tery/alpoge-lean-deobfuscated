/- Reading edition
Shows that an entire function on ℂⁿ with polynomial growth is a multivariable polynomial,
using inductive slicing through Fin.cons with the one-variable Liouville statement and
norm and differentiability lemmas.
-/

import Mathlib

open Metric Set

namespace ArithmeticCore.Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialGrowthLiouville

theorem exists_polynomial_of_entire_polynomial_growth (k : ℕ) : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ C : ℝ,
    (∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) → ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ ∀ z, p.eval z = f z := by
  induction k with
  | zero =>
    intro f hf C hC
    have hb : Bornology.IsBounded (range f) := by
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨z, rfl⟩; simpa using hC z⟩
    refine ⟨Polynomial.C (f 0), by simp, fun z => ?_⟩
    simp [hf.apply_eq_apply_of_bounded hb z 0]
  | succ k ih =>
    intro f hf C hC
    have hCNonneg : 0 ≤ C := by
      have := hC 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at this
      exact (norm_nonneg _).trans this
    have hg : Differentiable ℂ (dslope f 0) := by
      have := (Complex.differentiableOn_dslope (f := f) (s := univ) (c := 0) Filter.univ_mem).2
        hf.differentiableOn
      exact fun z => (this z (mem_univ z)).differentiableAt Filter.univ_mem
    obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) 1, ‖dslope f 0 z‖ ≤ M :=
      (isCompact_closedBall 0 1).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hbound : ∀ z, ‖dslope f 0 z‖ ≤ max M (2 * (C + ‖f 0‖)) * (1 + ‖z‖) ^ k := by
      intro z
      have hmax : 0 ≤ max M (2 * (C + ‖f 0‖)) :=
        le_max_of_le_right (by positivity)
      have hPowBound8 : 1 ≤ (1 + ‖z‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg z])
      by_cases hz : ‖z‖ ≤ 1
      · calc ‖dslope f 0 z‖ ≤ M := hM z (by simpa using hz)
          _ ≤ max M (2 * (C + ‖f 0‖)) := le_max_left _ _
          _ ≤ _ := le_mul_of_one_le_right hmax hPowBound8
      · rw [not_le] at hz
        have hZero : 0 < ‖z‖ := by linarith
        have hDslope : z * dslope f 0 z = f z - f 0 := by
          simpa using sub_smul_dslope f 0 z
        have h1 : ‖z‖ * ‖dslope f 0 z‖ ≤ C * (1 + ‖z‖) ^ (k + 1) + ‖f 0‖ := by
          rw [← norm_mul, hDslope]
          exact (norm_sub_le _ _).trans (by linarith [hC z])
        have h2 : C * (1 + ‖z‖) ^ (k + 1) + ‖f 0‖ ≤ (C + ‖f 0‖) * (1 + ‖z‖) ^ k * (2 * ‖z‖) := by
          have e : (1 + ‖z‖) ^ (k + 1) = (1 + ‖z‖) ^ k * (1 + ‖z‖) := pow_succ _ _
          have : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖z‖) ^ k * (2 * ‖z‖) := by
            have : 1 ≤ (1 + ‖z‖) ^ k * (2 * ‖z‖) := by nlinarith
            nlinarith [norm_nonneg (f 0)]
          rw [e]
          nlinarith [norm_nonneg (f 0), mul_nonneg hCNonneg (le_trans zero_le_one hPowBound8)]
        have h3 : ‖dslope f 0 z‖ ≤ 2 * (C + ‖f 0‖) * (1 + ‖z‖) ^ k := by
          have := h1.trans h2
          nlinarith
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    obtain ⟨p, hpd, hpe⟩ := ih (dslope f 0) hg _ hbound
    refine ⟨Polynomial.C (f 0) + Polynomial.X * p, ?_, fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_X_le (R := ℂ)
      omega
    · have hDslope : z * dslope f 0 z = f z - f 0 := by
        simpa using sub_smul_dslope f 0 z
      simp [hpe, hDslope]

theorem norm_fin_cons_le {n : ℕ} (z : ℂ) (ξ : Fin n → ℂ) :
    ‖(Fin.cons z ξ : Fin (n + 1) → ℂ)‖ ≤ ‖z‖ + ‖ξ‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using le_add_of_nonneg_left (norm_nonneg z) |>.trans' (norm_le_pi_norm ξ j)

theorem differentiable_fin_cons_head {n : ℕ} (ξ : Fin n → ℂ) :
    Differentiable ℂ fun z : ℂ => (Fin.cons z ξ : Fin (n + 1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

theorem differentiable_fin_cons_tail {n : ℕ} (z : ℂ) :
    Differentiable ℂ fun ξ : Fin n → ℂ => (Fin.cons z ξ : Fin (n + 1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply j

theorem exists_mvPolynomial_of_polynomial_growth {n : ℕ} (f : (Fin n → ℂ) → ℂ) (hf : Differentiable ℂ f) (C : ℝ) (k : ℕ)
    (hC : ∀ ξ, ‖f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k) : ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ, MvPolynomial.eval ξ M = f ξ := by
  induction n generalizing C with
  | zero =>
    refine ⟨MvPolynomial.C (f 0), fun ξ => ?_⟩
    simp [Subsingleton.elim ξ 0]
  | succ n ih =>
    have hCNonneg : 0 ≤ C := by
      have := hC 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at this
      exact (norm_nonneg _).trans this
    have hcons : ∀ (z : ℂ) (ξ : Fin n → ℂ),
        ‖f (Fin.cons z ξ)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖z‖) ^ k := by
      intro z ξ
      refine (hC _).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) hCNonneg
      nlinarith [norm_fin_cons_le z ξ, norm_nonneg z, norm_nonneg ξ]
    let s : Finset ℕ := Finset.range (k + 1)
    let v : ℕ → ℂ := fun m => (m : ℂ)
    have hWitness : Set.InjOn v s := fun a _ b _ hab => by simpa [v] using hab
    have hInterp4 : ∀ (ξ : Fin n → ℂ) (z : ℂ),
        f (Fin.cons z ξ) = ∑ m ∈ s, f (Fin.cons (v m) ξ) * (Lagrange.basis s v m).eval z := by
      intro ξ z
      obtain ⟨p, hpd, hpe⟩ := exists_polynomial_of_entire_polynomial_growth k (fun z => f (Fin.cons z ξ))
        (hf.comp (differentiable_fin_cons_head ξ)) _ (hcons · ξ)
      have hdeg : p.degree < s.card := by
        rw [Finset.card_range]
        exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hpd)
      have := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hWitness hdeg)
      rw [← hpe z, this, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [hpe]
    have hSlice : ∀ m : ℕ, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ, MvPolynomial.eval ξ Q = f (Fin.cons (v m) ξ) := by
      intro m
      refine ih (fun ξ => f (Fin.cons (v m) ξ)) (hf.comp (differentiable_fin_cons_tail _))
        (C * (1 + ‖v m‖) ^ k) fun ξ => ?_
      calc ‖f (Fin.cons (v m) ξ)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖v m‖) ^ k := hcons _ _
        _ = C * (1 + ‖v m‖) ^ k * (1 + ‖ξ‖) ^ k := by ring
    choose Q hQ using hSlice
    refine ⟨∑ m ∈ s, MvPolynomial.rename Fin.succ (Q m) *
      Polynomial.aeval (MvPolynomial.X 0) (Lagrange.basis s v m), fun ξ => ?_⟩
    conv_rhs => rw [← Fin.cons_self_tail ξ, hInterp4]
    simp only [map_sum, map_mul, MvPolynomial.eval_rename]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    · rw [← hQ]
      rfl
    · rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X, Polynomial.eval]
      congr 1
      ext c
      simp

end ArithmeticCore.Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialGrowthLiouville
