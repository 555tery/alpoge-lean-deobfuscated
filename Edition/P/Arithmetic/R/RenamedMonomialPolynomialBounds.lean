/- Reading edition
Proves elementary integer log height facts and coefficient description of renamed
polynomials times monomials, combining them to show polynomial bounds survive renaming and
multiplication by monomials or monomial differences.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open MvPolynomial

namespace ArithmeticCore.UniformSelection.HasSmallRelation3

private theorem logHeight_nonneg_aux (x : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem integerLogHeight_zero2 : ArithmeticCore.integerLogHeight 0 = 0 := by
  simp [ArithmeticCore.integerLogHeight]

private theorem integerLogHeight_sub_le (x y : ℤ) : ArithmeticCore.integerLogHeight (x - y) ≤
    ArithmeticCore.integerLogHeight x + ArithmeticCore.integerLogHeight y + Real.log 2 := by
  unfold ArithmeticCore.integerLogHeight
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have hWitness : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have hTriangle : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem coeff_rename_mul_monomial_cases {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem totalDegree_monomial_le2 {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem polynomialBound_rename_mul_monomial : PolynomialBoundRenameMonomial := by
  unfold PolynomialBoundRenameMonomial
  intro ι ι' e k k' Q J F a a' he hQJLe hF ha ha'
  unfold ArithmeticCore.SmallHeight at hF ⊢
  obtain ⟨hdeg, hcoeff⟩ := hF
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hIndexJ : 0 ≤ J := by linarith
  have hUpper : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * ArithmeticCore.integerLogHeight c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [integerLogHeight_zero2, mul_zero]
      exact hIndexJ
    · have h := hcoeff d
      push_cast at h
      exact h
  have hDegBound : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (totalDegree_monomial_le2 b)
      _ ≤ k' := by omega
  refine ⟨⟨hDegBound a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := hUpper _ (coeff_rename_mul_monomial_cases he F a m)
    have h2 := mul_nonneg hQNonneg (logHeight_nonneg_aux ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (hDegBound a ha) (hDegBound a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := hUpper _ (coeff_rename_mul_monomial_cases he F a m)
    have h2 := hUpper _ (coeff_rename_mul_monomial_cases he F a' m)
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left hLogTwoLeOne hQNonneg
    have h4 := mul_le_mul_of_nonneg_left (integerLogHeight_sub_le ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) hQNonneg
    nlinarith

end ArithmeticCore.UniformSelection.HasSmallRelation3
