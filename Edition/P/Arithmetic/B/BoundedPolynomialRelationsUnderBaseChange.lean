/- Reading edition
Shows that mapping coefficients along a field embedding preserves degree bounds,
compatible coefficient conditions and the polynomial divisibility relations used in the
construction.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
    ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace growth_parameters_map

variable {E M : Type} [Field E] [Field M] (i : E →+* M)

theorem totalDegree_map_le2 (P : MvPolynomial (Fin 2) E) : (map i P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset i P)

theorem map_up2 (f : Polynomial ℤ) : map i (up f E) = up f M := by
  unfold up
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Polynomial.aeval_monomial]

theorem map_aeval_X_zero (r : Polynomial E) :
    map i (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) E) r) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) M) (r.map i) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | monomial k a => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem map_ratioScalar_of_int_coeffs (c : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    map i (ratio_scalar_descends c 1 (X 0) (X 1) j : MvPolynomial (Fin 2) E) = ratio_scalar_descends c 1 (X 0) (X 1) j := by
  simp [ratio_scalar_descends]

theorem within_bounds_map (n : ℕ) (Q : E → Prop) (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q))
    {P : MvPolynomial (Fin 2) E} (h : withinBounds n E Q P) : withinBounds n M Q' (map i P) :=
  ⟨(totalDegree_map_le2 i P).trans h.1, fun m => by rw [coeff_map]; exact hQ _ (h.2 m)⟩

theorem bounded_divisibility_relation_map (n : ℕ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) E) (Q : E → Prop)
    (Q' : M → Prop) (hQ : ∀ q, Q q → Q' (i q)) (P : MvPolynomial (Fin 2) E)
    (h : ArithmeticCore.DiophantineExamples.Field.IntegralWithBoundedCoeffs n f Φ Q P) :
    ArithmeticCore.DiophantineExamples.Field.IntegralWithBoundedCoeffs n f (map i Φ) Q' (map i P) := by
  obtain ⟨h0, r, hr, hd⟩ := h
  refine ⟨within_bounds_map i n Q Q' hQ h0, fun j => (r j).map i, fun j => ?_, ?_⟩
  · rw [← map_aeval_X_zero]; exact within_bounds_map i n Q Q' hQ (hr j)
  · have := map_dvd (MvPolynomial.map i) hd
    simpa only [map_add, map_sum, map_mul, map_pow, map_aeval_X_zero, map_up2] using this

end growth_parameters_map

theorem growth_parameters_map : GrowthParametersMap := by
  intro n c f E M _ _ i Φ Q Q' hQ hc
  obtain ⟨π, g, h, A, U, r, invariantSubring, hW, hE, hA, hU, hdeg, hMon, hr, h1, h2, h3, h4⟩ := hc
  refine ⟨map i π, map i g, map i h, map i A, map i U, r.map i,
    fun a b d => map i (invariantSubring a b d), ?_⟩
  have expo := growth_parameters_map.bounded_divisibility_relation_map i n f Φ Q Q' hQ
  refine ⟨?_, fun a b d => expo _ (hE a b d), growth_parameters_map.within_bounds_map i n Q Q' hQ hA,
    growth_parameters_map.within_bounds_map i n Q Q' hQ hU,
    lt_of_le_of_lt (Nat.add_le_add_right (growth_parameters_map.totalDegree_map_le2 i A) _) hdeg, hMon.map i, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> exact expo _ (hW _ (by simp))
  · rw [← growth_parameters_map.map_aeval_X_zero]; exact growth_parameters_map.within_bounds_map i n Q Q' hQ hr
  · simpa only [map_sub, map_mul, growth_parameters_map.map_aeval_X_zero] using map_dvd (map i) h1
  · simpa only [map_sub, map_mul, map_pow, growth_parameters_map.map_up2] using map_dvd (map i) h2
  · simpa only [map_sub, map_mul, map_pow, map_sum, growth_parameters_map.map_up2] using map_dvd (map i) h3
  · intro j a
    obtain ⟨hFactBound, hFourB⟩ := h4 j a
    refine ⟨fun ha => ⟨?_, ?_⟩, ?_⟩
    · simpa only [map_sub, map_mul, map_pow, growth_parameters_map.map_up2, growth_parameters_map.map_ratioScalar_of_int_coeffs]
        using map_dvd (map i) (hFactBound ha).1
    · simpa only [map_sub, map_mul, map_pow, map_add, growth_parameters_map.map_up2, growth_parameters_map.map_ratioScalar_of_int_coeffs]
        using map_dvd (map i) (hFactBound ha).2
    · simpa only [map_sub, map_mul, map_pow, growth_parameters_map.map_up2] using map_dvd (map i) hFourB

end ArithmeticCore.DiophantineExamples.Field
