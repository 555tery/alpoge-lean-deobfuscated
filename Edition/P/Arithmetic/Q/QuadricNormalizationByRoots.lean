/- Reading edition
Normalizes coordinates satisfying two quadratic relations with α⁴ = 2 by roots of unity
into a quadric family with δ² = −2 and β⁸ = γ⁸ = 4, up to a coordinate permutation.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace quadric_normalization

theorem exists_root_of_pow_eq {k M : Type} [Field k] [IsAlgClosed k] [Field M] (ψ : k →+* M) {n : ℕ} (hn : 0 < n)
    (s : k) (x c : M) (h : x ^ n = ψ s * c ^ n) : ∃ ζ : k, ζ ^ n = s ∧ x = ψ ζ * c := by
  by_cases hc : c = 0
  · obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq s hn
    refine ⟨ζ, hζ, ?_⟩
    subst hc
    rw [zero_pow hn.ne', mul_zero] at h
    rw [mul_zero]
    exact (pow_eq_zero_iff hn.ne').mp h
  · have hp : (Polynomial.X ^ n - Polynomial.C s : Polynomial k) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hn s
    have hComparison5 : c ^ n ≠ 0 := pow_ne_zero _ hc
    have hr : ((Polynomial.X ^ n - Polynomial.C s).map ψ).IsRoot (x / c) := by
      simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, div_pow, h]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := RingHom.mem_range.mp ((IsAlgClosed.splits _).mem_range_of_isRoot hp hr)
    refine ⟨ζ, ?_, ?_⟩
    · apply ψ.injective
      rw [map_pow, hζ, div_pow, h]
      field_simp
    · rw [hζ]
      field_simp

theorem normalize_to_quadric {k L : Type} [Field k] [Field L] [Algebra k L] (y : Fin 4 →
    L) (z0 hOneLeZ2 topGram three_term_ratio_bound α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : hOneLeZ2 ^ 8 = 1) (h2 : topGram ^ 8 = -1) (h3 : three_term_ratio_bound ^ 8 = -1)
    (e1 : (algebraMap k L z0 * y 0) ^ 2 + (algebraMap k L hOneLeZ2 * y 1) ^ 2 =
      algebraMap k L α * (algebraMap k L topGram * y 2) * (algebraMap k L three_term_ratio_bound * y 3))
    (e2 : (algebraMap k L topGram * y 2) ^ 2 + (algebraMap k L three_term_ratio_bound * y 3) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * y 0) * (algebraMap k L hOneLeZ2 * y 1)) :
    ∃ δ β γ : k, δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ SatisfiesOcticQuadrics δ β γ y := by
  refine ⟨α ^ 2 * topGram ^ 4 * z0 ^ 4, α * topGram * three_term_ratio_bound * z0 ^ 6, -(α * z0 * hOneLeZ2 * topGram ^ 6),
    ?_, ?_, ?_, ?_⟩
  · rw [show (α ^ 2 * topGram ^ 4 * z0 ^ 4) ^ 2 = α ^ 4 * topGram ^ 8 * z0 ^ 8 by ring, hα, h2, h0]
    norm_num
  · rw [show (α * topGram * three_term_ratio_bound * z0 ^ 6) ^ 8 = (α ^ 4) ^ 2 * topGram ^ 8 *
      three_term_ratio_bound ^ 8 * (z0 ^ 8) ^ 6 by ring,
      hα, h2, h3, h0]
    norm_num
  · rw [show (-(α * z0 * hOneLeZ2 * topGram ^ 6)) ^ 8 = (α ^ 4) ^ 2 * z0 ^ 8 * hOneLeZ2 ^ 8 * (topGram ^ 8) ^ 6 by ring,
      hα, h0, h1, h2]
    norm_num
  · have H0 : (algebraMap k L z0) ^ 8 = 1 := by rw [← map_pow, h0, map_one]
    have H2 : (algebraMap k L topGram) ^ 8 = -1 := by rw [← map_pow, h2, map_neg, map_one]
    simp only [SatisfiesOcticQuadrics, Algebra.smul_def, map_mul, map_pow, map_neg]
    set a := algebraMap k L α
    set w0 := algebraMap k L z0
    set hWidthBound := algebraMap k L hOneLeZ2
    set two_mul_dist_le_of_geodesics := algebraMap k L topGram
    set hMul7 := algebraMap k L three_term_ratio_bound
    constructor
    · linear_combination (a ^ 2 * two_mul_dist_le_of_geodesics ^ 4 * w0 ^ 4) * w0 ^ 6 * e1
        + (-(a ^ 2 * two_mul_dist_le_of_geodesics ^ 4 * w0 ^ 4 * y 0 ^ 2) - a ^ 2 * w0 ^ 2 * hWidthBound ^ 2 *
            two_mul_dist_le_of_geodesics ^ 4 * y 1 ^ 2) * H0
        + (-(a ^ 2 * w0 ^ 2 * hWidthBound ^ 2 * two_mul_dist_le_of_geodesics ^ 4 * y 1 ^ 2)) * H2
    · linear_combination (-(a ^ 2 * two_mul_dist_le_of_geodesics ^ 4 * w0 ^ 4) * two_mul_dist_le_of_geodesics ^ 6) * e2
        + (a ^ 2 * two_mul_dist_le_of_geodesics ^ 2 * hMul7 ^ 2 * w0 ^ 4 * y 3 ^ 2) * H0
        + (a ^ 2 * two_mul_dist_le_of_geodesics ^ 4 * w0 ^ 4 * y 2 ^ 2 + a ^ 2 * two_mul_dist_le_of_geodesics ^ 2 *
            hMul7 ^ 2 * w0 ^ 4 * y 3 ^ 2) * H2

end quadric_normalization

namespace quadric_normalization

theorem exists_permutation_satisfying_octic_quadrics {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 →
    L) (p1 p2 hStep16 : Fin 4)
    (n1 : p1 ≠ 0) (hFirstBound4 : p2 ≠ 0) (sampleDegrees : hStep16 ≠ 0) (hFirstBound2 : p1 ≠ p2) (hRatioOneThreeNe :
        p1 ≠ hStep16) (hPair23_3 : p2 ≠ hStep16)
    (z0 hOneLeZ2 topGram three_term_ratio_bound α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : hOneLeZ2 ^ 8 = 1) (h2 : topGram ^ 8 = -1) (h3 : three_term_ratio_bound ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a 0) ^ 2 + (algebraMap k L hOneLeZ2 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L topGram * a p2) * (algebraMap k L three_term_ratio_bound * a hStep16))
    (e2 : (algebraMap k L topGram * a p2) ^ 2 + (algebraMap k L three_term_ratio_bound * a hStep16) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a 0) * (algebraMap k L hOneLeZ2 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      SatisfiesOcticQuadrics δ β γ (a ∘ swapOneSucc j) := by
  have c1 : p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  have c2 : p2 = 1 ∨ p2 = 2 ∨ p2 = 3 := by omega
  have finiteness_branch_of_auxiliary_results : hStep16 = 1 ∨ hStep16 = 2 ∨ hStep16 = 3 := by omega
  rcases c1 with rfl | rfl | rfl <;> rcases c2 with rfl | rfl | rfl <;>
    rcases finiteness_branch_of_auxiliary_results with rfl | rfl | rfl
  all_goals first
    | (exfalso; revert n1 hFirstBound4 sampleDegrees hFirstBound2 hRatioOneThreeNe hPair23_3; decide)
    | (refine ⟨0, normalize_to_quadric _ z0 hOneLeZ2 topGram three_term_ratio_bound α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨0, normalize_to_quadric _ z0 hOneLeZ2 three_term_ratio_bound topGram α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, normalize_to_quadric _ z0 hOneLeZ2 topGram three_term_ratio_bound α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨1, normalize_to_quadric _ z0 hOneLeZ2 three_term_ratio_bound topGram α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, normalize_to_quadric _ z0 hOneLeZ2 topGram three_term_ratio_bound α hα h0 h1 h2 h3 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)
    | (refine ⟨2, normalize_to_quadric _ z0 hOneLeZ2 three_term_ratio_bound topGram α hα h0 h1 h3 h2 ?_ ?_⟩ <;>
        simp [swapOneSucc, Equiv.swap_apply_def] <;>
        first | linear_combination e1 | linear_combination e2)

theorem sym {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L)
    (p0 p1 p2 hStep16 : Fin 4) (hPair01_2 : p0 ≠ p1) (h02 : p0 ≠ p2) (hRatio03NeZero : p0 ≠ hStep16) (hFirstBound2 : p1 ≠ p2)
    (hRatioOneThreeNe : p1 ≠ hStep16) (hPair23_3 : p2 ≠ hStep16) (z0 hOneLeZ2 topGram three_term_ratio_bound α : k)
    (hα : α ^ 4 = 2) (h0 : z0 ^ 8 = 1) (h1 : hOneLeZ2 ^ 8 = 1) (h2 : topGram ^ 8 = -1) (h3 : three_term_ratio_bound ^ 8 = -1)
    (e1 : (algebraMap k L z0 * a p0) ^ 2 + (algebraMap k L hOneLeZ2 * a p1) ^ 2 =
      algebraMap k L α * (algebraMap k L topGram * a p2) * (algebraMap k L three_term_ratio_bound * a hStep16))
    (e2 : (algebraMap k L topGram * a p2) ^ 2 + (algebraMap k L three_term_ratio_bound * a hStep16) ^ 2 =
      algebraMap k L α * (algebraMap k L z0 * a p0) * (algebraMap k L hOneLeZ2 * a p1)) :
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧
      SatisfiesOcticQuadrics δ β γ (a ∘ swapOneSucc j) := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by norm_num : 0 < 8)
  have hz : p0 = 0 ∨ p1 = 0 ∨ p2 = 0 ∨ hStep16 = 0 := by omega
  have hStepAux5 : (ω * z0) ^ 8 = -1 := by rw [mul_pow, hω, h0]; ring
  have g1 : (ω * hOneLeZ2) ^ 8 = -1 := by rw [mul_pow, hω, h1]; ring
  have g2 : (ω * topGram) ^ 8 = 1 := by rw [mul_pow, hω, h2]; ring
  have hComp10 : (ω * three_term_ratio_bound) ^ 8 = 1 := by rw [mul_pow, hω, h3]; ring
  rcases hz with rfl | rfl | rfl | rfl
  · exact exists_permutation_satisfying_octic_quadrics a p1 p2 hStep16 hPair01_2.symm h02.symm hRatio03NeZero.symm
      hFirstBound2 hRatioOneThreeNe hPair23_3 z0 hOneLeZ2 topGram three_term_ratio_bound α hα h0 h1 h2 h3
      e1 e2
  · exact exists_permutation_satisfying_octic_quadrics a p0 p2 hStep16 hPair01_2 hFirstBound2.symm
      hRatioOneThreeNe.symm h02 hRatio03NeZero hPair23_3 hOneLeZ2 z0 topGram three_term_ratio_bound α hα h1 h0 h2 h3
      (by linear_combination e1) (by linear_combination e2)
  · exact exists_permutation_satisfying_octic_quadrics a hStep16 p0 p1 hPair23_3.symm h02 hFirstBound2
      hRatio03NeZero.symm hRatioOneThreeNe.symm hPair01_2 (ω * topGram) (ω * three_term_ratio_bound) (ω * z0)
      (ω * hOneLeZ2) α hα g2 hComp10 hStepAux5 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)
  · exact exists_permutation_satisfying_octic_quadrics a p2 p0 p1 hPair23_3 hRatio03NeZero hRatioOneThreeNe
      h02.symm hFirstBound2.symm hPair01_2 (ω * three_term_ratio_bound) (ω * topGram) (ω * z0)
      (ω * hOneLeZ2) α hα hComp10 g2 hStepAux5 g1
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e2)
      (by simp only [map_mul]; linear_combination (algebraMap k L ω) ^ 2 * e1)

end quadric_normalization

theorem quadric_normalization : OcticQuadricsAfterPermutation := by
  intro k L _ _ _ _ _ a h
  obtain ⟨σ, α', A, B, C, E, hα, hA, hB, hC, hE, e1, e2⟩ := h
  beta_reduce at hA hB hC hE
  let ψ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp (algebraMap k L)
  have hψ : ∀ s : k, ψ s = algebraMap L (AlgebraicClosure L) (algebraMap k L s) := fun _ => rfl
  obtain ⟨α, hα', rfl⟩ := quadric_normalization.exists_root_of_pow_eq ψ (n := 4) (by norm_num) 2 α' 1 (by
    rw [hα, map_ofNat]; ring)
  obtain ⟨z0, h0, rfl⟩ := quadric_normalization.exists_root_of_pow_eq ψ (n := 8) (by norm_num) 1 A
    (algebraMap L (AlgebraicClosure L) (a (σ 0))) (by rw [hA, map_one ψ, one_mul, map_pow])
  obtain ⟨hOneLeZ2, h1, rfl⟩ := quadric_normalization.exists_root_of_pow_eq ψ (n := 8) (by norm_num) 1 B
    (algebraMap L (AlgebraicClosure L) (a (σ 1))) (by rw [hB, map_one ψ, one_mul, map_pow])
  obtain ⟨topGram, h2, rfl⟩ := quadric_normalization.exists_root_of_pow_eq ψ (n := 8) (by norm_num) (-1) C
    (algebraMap L (AlgebraicClosure L) (a (σ 2))) (by rw [hC, map_neg ψ, map_one ψ, map_pow]; ring)
  obtain ⟨three_term_ratio_bound, h3, rfl⟩ := quadric_normalization.exists_root_of_pow_eq ψ (n := 8) (by norm_num) (-1) E
    (algebraMap L (AlgebraicClosure L) (a (σ 3))) (by rw [hE, map_neg ψ, map_one ψ, map_pow]; ring)
  apply quadric_normalization.sym a (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) z0 hOneLeZ2 topGram three_term_ratio_bound α hα' h0 h1 h2 h3
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e1 ⊢
    linear_combination e1
  · apply (algebraMap L (AlgebraicClosure L)).injective
    simp only [hψ, map_add, map_mul, map_pow, mul_one] at e2 ⊢
    linear_combination e2

end ArithmeticCore.PlaneOctic2
