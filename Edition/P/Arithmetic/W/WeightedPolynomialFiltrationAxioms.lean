/- Reading edition
Proves that coefficientwise weighted polynomial levels are monotone, contain one at level
zero, and respect multiplication by adding levels.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : AlgebraFiltration k A}

private theorem mem_polynomial_level_iff {n : ℕ} {G : A[X]} :
    G ∈ polynomialLevel F n ↔ ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem coeff_mul_mem_sub_level {m n a b : ℕ} {G H : A[X]} (hG : G ∈ polynomialLevel F m)
    (hH : H ∈ polynomialLevel F n) : G.coeff a * H.coeff b ∈ F.level (m + n - (a + b)) := by
  rw [mem_polynomial_level_iff] at hG hH
  rcases le_or_gt a m with ha | ha
  · rcases le_or_gt b n with hb | hb
    · have h := F.mul_mem ((hG a).1 ha) ((hH b).1 hb)
      rwa [show m - a + (n - b) = m + n - (a + b) by omega] at h
    · simp [(hH b).2 hb]
  · simp [(hG a).2 ha]

private theorem coeff_mul_eq_zero_of_sum_lt {m n a b : ℕ} {G H : A[X]} (hG : G ∈ polynomialLevel F m)
    (hH : H ∈ polynomialLevel F n) (h : m + n < a + b) : G.coeff a * H.coeff b = 0 := by
  rw [mem_polynomial_level_iff] at hG hH
  rcases le_or_gt a m with ha | ha
  · simp [(hH b).2 (by omega)]
  · simp [(hG a).2 ha]

theorem polynomial_level_filtration_axioms : polynomialLevelAxioms := by
  intro k A _ _ _ F
  refine ⟨fun m n hmn G hG => ?_, ?_, fun m n G H hG hH => ?_⟩
  · rw [mem_polynomial_level_iff] at hG ⊢
    refine fun j => ⟨fun hj => ?_, fun hj => (hG j).2 (by omega)⟩
    rcases le_or_gt j m with h | h
    · exact F.mono (by omega) ((hG j).1 h)
    · simp [(hG j).2 h]
  · rw [mem_polynomial_level_iff]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · simpa [Nat.le_zero.mp hj] using F.one_mem
    · simp [coeff_one, hj.ne']
  · rw [mem_polynomial_level_iff]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [coeff_mul]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      exact coeff_mul_mem_sub_level hG hH
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => coeff_mul_eq_zero_of_sum_lt hG hH ?_
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
