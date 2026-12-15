/- Reading edition
Bounds degrees and constant terms of linear forms X − c, deduces vanishing constant
coefficients under a nondegeneracy hypothesis, and obtains a place where two low degree
functions both vanish.
-/

import P.Vojta.P.PlaceVanishingAndMaximalIdeal
noncomputable section
namespace ArithmeticCore.Vojta.PlaneCurveDerivatives
open MvPolynomial ValuedFunctionFields IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem degreeOf_X_sub_C_le (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem coeff_zero_X_sub_C (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem coeff_zero_eq_zero_of_vanishing (hP : PlaneCurveCoordinateFacts) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (coordinateForm D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.jet_block_map_eq_top p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem exists_common_zero_place (hC : FunctionFieldInputs) (degreeAxioms : degreeAxiomsHold) (hP : PlaneCurveCoordinateFacts) [IsCurveFunctionField ℂ K] (u v : K)
    (D : ℕ) (hu : functionDegree ℂ u < D) (hWitness : functionDegree ℂ v < D)
    (H : ∀ y, aeval ![u, v] (coordinateForm D y) = 0 → y (0, 0) = 0) : ∃ P : Place5 ℂ K, P.OrderAtLeast3 1 u ∧ P.OrderAtLeast3 1 v := by
  have H' := coeff_zero_eq_zero_of_vanishing hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, hKer, hBasicBound, hdNonneg⟩ := exists_irreducible_relation hC degreeAxioms hP u v hnc
    have hGNonneg : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((hKer G).2 dvd_rfl)
    let A := (Algebra.adjoin ℂ (Set.range ![u, v])).toSubring
    have hmem : ∀ j, ![u, v] j ∈ A := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
    let I : Ideal A := Ideal.span {⟨u, hmem 0⟩, ⟨v, hmem 1⟩}
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
      have ha : (a : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := a.2
      have hb : (b : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := b.2
      rw [← MvPolynomial.aeval_range] at ha hb
      obtain ⟨auxWidth, hqa⟩ := ha
      obtain ⟨hDegBound7, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (auxWidth * X 0 + hDegBound7 * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] auxWidth = a := hqa
        have e2 : aeval ![u, v] hDegBound7 = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (hKer _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, hGNonneg, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have hNonzero : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : Place5 ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), hNonzero⟩
    have hControl4 : ∀ j, P.OrderAtLeast3 1 (![u, v] j) := fun j =>
      ge_one_of_mem_maximalIdeal hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, hControl4 0, hControl4 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (degreeOf_X_sub_C_le 0 j c).trans hD) (by simp [hc])
      rw [coeff_zero_X_sub_C] at this; exact neg_eq_zero.1 this
    have hdNonneg : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (degreeOf_X_sub_C_le 1 j d).trans hD) (by simp [hd])
      rw [coeff_zero_X_sub_C] at this; exact neg_eq_zero.1 this
    haveI := hC.liftExt ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place5 ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, hdNonneg, map_zero]

end ArithmeticCore.Vojta.PlaneCurveDerivatives
