/- Reading edition
Establishes countability and denominator clearing for rational multivariate polynomials,
transfers rational polynomial vanishing along specializations, and proves algebraicity and
finiteness of complex solutions to a polynomial root condition.
-/

import P.Arithmetic.P.PolynomialSpecializationAndPowerSeries

noncomputable section

namespace ArithmeticCore.SearchHeights2.FiniteSpecialisationClassesStep

open MvPolynomial V.SchemeSetting2 RealizationExistenceStep

theorem countable_mvPolynomial {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem exists_int_mul_int_polynomial {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem aeval_eq_zero_of_specialization2 {N : ℕ} {η x : ℕ → ℂ} (hB : PrefixSpecialises N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := exists_int_mul_int_polynomial g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem isAlgebraic_adjoin_of_simpleRootBound (hC : SignedPolynomialCorrectness) (T : List ℕ) (η : ℕ → ℂ) (q : SearchProcedure2) (a : ℂ)
    (h : IsSimpleRootRelation q a (selectCoordinates T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, selectCoordinates T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : selectCoordinates T η l = η (T.get ⟨l, hl⟩) := by simp [selectCoordinates, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : selectCoordinates T η l = 0 := by simp [selectCoordinates, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨selectCoordinates T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (prepend Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (prepend a (selectCoordinates T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = selectCoordinates T η := by
      funext l
      simp [v]
    rw [ringHom_comp_aeval, comp_prepend, hf]
    simp
  refine ⟨aeval (prepend Polynomial.X fun l => Polynomial.C (v l)) (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [derivative_aeval_prepend_X, hk, map_zero] at this
    apply h.2
    rw [val_eq_aeval_val_x hC, derivative_val_x_eq_pderiv hC]
    exact this
  · exact (hk _).trans ((val_eq_aeval_val_x hC _ q).symm.trans h.1)

theorem finite_roots_of_poly_relation (hC : SignedPolynomialCorrectness) (q : SearchProcedure2) (u : ℕ → ℂ) :
    {a | IsSimpleRootRelation q a u}.Finite := by
  let P : Polynomial ℂ := aeval (prepend Polynomial.X fun l => Polynomial.C (u l)) (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have hWitness : ∀ a, q.val (prepend a u) = P.eval a := fun a => by rw [val_eq_aeval_val_x hC, eval_aeval_prepend_X]
  have hd : ∀ a, (q.partialDerivative 0).val (prepend a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [val_eq_aeval_val_x hC, derivative_val_x_eq_pderiv hC, derivative_aeval_prepend_X, eval_aeval_prepend_X]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, hWitness] using ha.1

end ArithmeticCore.SearchHeights2.FiniteSpecialisationClassesStep
