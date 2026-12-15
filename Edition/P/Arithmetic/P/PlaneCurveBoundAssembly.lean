/- Reading edition
Combines tangent dimension, cross-product gradient, shear nonvanishing and shear height
bounds with the homogeneous lower bound to prove the plane curve height inequality, noting
nonsingular zeros force positive degree.
-/

import P.Arithmetic.P.PlaneCurveShearStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open NumberField Height MvPolynomial Module

namespace PlaneCurveBoundAssembly

theorem eq_zero_of_degree_zero_vanishing {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem degree_pos_of_nonsingular_zero {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (hOff2 : logSmoothPlaneCurve Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := eq_zero_of_degree_zero_vanishing hG hz
    obtain ⟨c, hc, -⟩ := hOff2 (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem cons_single_eq_vec {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem homogeneous_height_error_factor_mono {q m m' : ℕ} (h : m ≤ m') : homogeneousHeightErrorFactor q m ≤
    homogeneousHeightErrorFactor q m' := by
  unfold homogeneousHeightErrorFactor nullstellensatzDegreeBound
  gcongr

theorem shear_height_error_le {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (hCoeffBound : coeffHeight2 (shearFamily Λ G) ≤ coeffHeight2 (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (homogeneousHeightErrorFactor 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight2 (shearFamily Λ G) + finrank ℚ F) ≤
      ((homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ coeffHeight2 (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (homogeneousHeightErrorFactor 3 (N - 1 + Λ.card) : ℝ) ≤ homogeneousHeightErrorFactor 3 (N +
      2) := by exact_mod_cast homogeneous_height_error_factor_mono hcard
  have h1 : coeffHeight2 (shearFamily Λ G) + finrank ℚ F ≤
      (N + 1) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left hlog hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (homogeneousHeightErrorFactor 3 (N - 1 + Λ.card) : ℝ) * (coeffHeight2 (shearFamily Λ G) + finrank ℚ F)
      ≤ homogeneousHeightErrorFactor 3 (N - 1 + Λ.card) * ((N + 1) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ homogeneousHeightErrorFactor 3 (N + 2) * ((N + 1) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((homogeneousHeightErrorFactor 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeight2 (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end PlaneCurveBoundAssembly

open PlaneCurveBoundAssembly in
theorem plane_curve_bound_holds : PlaneCurveBoundAssembly := by
  intro hEval3 hExistence exists_lift5 hHomExt auxiliary_properties hCoeff N F _ _ Λ G z q y hG hOff2 hΛ hz hq htan hli
  have hN : 0 < N := degree_pos_of_nonsingular_zero hG hOff2 hz
  obtain rfl : q = 1 := le_antisymm (hExistence N F Λ G z q y hG hOff2 hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have hNondeg : LinearIndependent F ![z, y 0] := by rwa [cons_single_eq_vec] at hli
  obtain ⟨c, hc, hzy⟩ := exists_lift5 N F Λ G z (y 0) hG hOff2 hz (htan 0) hNondeg
  have hVal2 := auxiliary_properties F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at hVal2
  obtain ⟨hhom, hVanish⟩ := hHomExt N F Λ G hN hG hOff2
  have hMapEq12 := hEval3 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (shearFamily Λ G) hhom hVanish z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at hMapEq12
  linarith [shear_height_error_le hN (hCoeff N F Λ G hN hG)]

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
