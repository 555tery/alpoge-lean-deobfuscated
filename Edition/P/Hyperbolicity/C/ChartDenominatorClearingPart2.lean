/- Reading edition
Defines chart values as ratios over a discriminant, clears denominators for all large
exponents, and transfers algebraic relations and domination bounds from generic points to
all points of a period representation.
-/

import P.Hyperbolicity.P.PeriodPointPolynomialSpecialization
import P.Hyperbolicity.V.ValuativeDominationAndHomogeneousRelationsPart2

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def chartValues (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    ComplexVec n × ℂ) :
    ι → ℂ :=
  fun i => evalAtPointHom p (S i) / evalAtPointHom p (Polynomial.C Δ)

theorem exists_chart_denominator_clearing (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), evalPolynomialAtParams ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : ComplexVec n × ℂ, evalAtPointHom p (Polynomial.C Δ) ≠ 0 →
        evalAtPointHom p P = evalAtPointHom p (Polynomial.C Δ) ^ d * aeval (chartValues Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [evalPolynomialAtParams]
    · simp [evalAtPointHom]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← residue_hom_eq_fraction_value] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, residue_hom_eq_fraction_value, fraction_value_C]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← residue_hom_eq_fraction_value] at hP ⊢
      rw [map_mul, hP, residue_hom_eq_fraction_value, hS, map_mul, aeval_X]
      ring
    · have h : evalAtPointHom p (S i) = evalAtPointHom p (Polynomial.C Δ) * chartValues Δ S p i := by
        simp only [chartValues, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem exists_clearing_all_large_exponents (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : ComplexVec n × ℂ, evalAtPointHom p (Polynomial.C Δ) ≠ 0 →
        evalAtPointHom p P = evalAtPointHom p (Polynomial.C Δ) ^ d' * aeval (chartValues Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := exists_chart_denominator_clearing hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← residue_hom_eq_fraction_value] at hP ⊢
    rw [map_mul, map_pow, hP, residue_hom_eq_fraction_value, fraction_value_C, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem discriminant_ne_zero_on_points {Z : PeriodRepresentation n} (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {p : ComplexVec n × ℂ} (hp : p ∈
    Z.periodPoints2) :
    evalAtPointHom p (Polynomial.C Δ) ≠ 0 := by
  rw [hDataZ.point_eval_C_delta]
  exact hp.2

theorem chart_relation_vanishes {Z : PeriodRepresentation n} (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z)
    (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) : aeval (chartValues Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := exists_chart_denominator_clearing hS G
  have h0 := hDataZ.point_eval_zero_of_residue_zero (S := P) (by rw [residue_hom_eq_fraction_value, hP, hG, mul_zero]) hp
  rw [hP' p (discriminant_ne_zero_on_points hDataZ hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (discriminant_ne_zero_on_points hDataZ hp))

theorem norm_sq_const_mul {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : normSq2 (fun j => c * v j) = ‖c‖ ^
    2 * normSq2 v := by
  simp [normSq2, mul_pow, Finset.mul_sum]

theorem finite_bddAbove {Z : PeriodRepresentation n} (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (hB : EvaluationBoundOfDomination)
    (hS : ∀ i, evalPolynomialAtParams ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : Dominates2 k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.periodPoints2, ‖aeval (chartValues Δ S p) F‖ ^ 2 ≤ B * normSq2 fun j => aeval (chartValues Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := exists_clearing_all_large_exponents hS F
  choose d hG using fun j => exists_clearing_all_large_exponents hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : Dominates2 k (fun j => evalPolynomialAtParams ξ t (Q j)) (evalPolynomialAtParams ξ t P) := by
    simp only [hP, hQ]
    exact hd.mul_left2 _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q hDataZ hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := discriminant_ne_zero_on_points hDataZ hp
  have h1 := hB' p hp
  simp only [← point_eval_eq_eval_complexification, hP' p hΔ, hQ' _ p hΔ, norm_sq_const_mul, norm_mul, mul_pow] at h1
  have hc : 0 < ‖evalAtPointHom p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly
