/- Reading edition
Shows that the stated hypothesis on an embedded bivariate polynomial forces positive
degree in the second variable and nonzero specialization at every first coordinate.
-/

import P.ExplicitBounds.M.MonicShiftedReciprocalTransform

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

private def nestedToBivariate {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem nested_to_bivariate_left_inverse {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    nestedToBivariate (toIteratedPolynomial G) = G := by
  have h : nestedToBivariate.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [nestedToBivariate]
    · intro j
      fin_cases j <;> simp [nestedToBivariate]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem nested_natDegree_pos_of_large_height {G : MvPolynomial (Fin 2) K} {i : K →+* AlgNumbers}
    (hG : IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G)) :
    0 < (toIteratedPolynomial G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : toIteratedPolynomial G = C ((toIteratedPolynomial G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (toIteratedPolynomial G).coeff 0
  have hGEqEval : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← nested_to_bivariate_left_inverse G, hc]
    simp [nestedToBivariate]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) AlgNumbers →ₐ[AlgNumbers] Ω) :
      MvPolynomial (Fin 2) AlgNumbers →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : AlgNumbers[X] →ₐ[AlgNumbers] Ω) : AlgNumbers[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← hGEqEval]
    exact hxy
  have hMapAZero : a.map i = 0 := by
    by_contra hNonzero
    exact hx ⟨_, hNonzero, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp hMapAZero
  apply hirr.ne_zero
  rw [hGEqEval, ha0]
  simp

theorem specialization_ne_zero_of_large_height {G : MvPolynomial (Fin 2) K} {i : K →+* AlgNumbers}
    (hG : IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G))
    (x₀ : K) : (toIteratedPolynomial G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ toIteratedPolynomial G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have hLinearFactorDvdG : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd nestedToBivariate hdvd
    rw [nested_to_bivariate_left_inverse] at this
    simpa [nestedToBivariate] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) hLinearFactorDvdG
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have hNonzero : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap AlgNumbers Ω (i x₀) = 0 := by
      simpa [hNonzero] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end ArithBounds.FunctionFieldReduction
