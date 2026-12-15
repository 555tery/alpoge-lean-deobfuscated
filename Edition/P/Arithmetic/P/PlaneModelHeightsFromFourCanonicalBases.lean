/- Reading edition
Converts coefficient height bounds into plane model bounds and obtains a model of degree
at most 8g − 8 with height controlled by a four-canonical basis.
-/

module
public import P.Arithmetic.U.UniformPlaneEquationAndCoordinates

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Module Polynomial IntermediateField
open scoped Polynomial.Bivariate

private theorem bivariate_equiv_coeff {R : Type*} [CommSemiring R] (G : R[X][Y]) (m : Fin 2 →₀ ℕ) :
    (Bivariate.equivMvPolynomial R G).coeff m = (G.coeff (m 1)).coeff (m 0) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial i a =>
      have hm : Bivariate.equivMvPolynomial R (monomial j (monomial i a)) =
          MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_mul, map_pow,
          map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
          Bivariate.equivMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      have hs : Finsupp.single 0 i + Finsupp.single 1 j = m ↔ i = m 0 ∧ j = m 1 := by
        constructor
        · rintro rfl
          simp
        · rintro ⟨rfl, rfl⟩
          ext k
          fin_cases k <;> simp
      rw [hm, MvPolynomial.coeff_monomial, coeff_monomial]
      simp only [hs]
      by_cases h2 : j = m 1 <;> simp [h2, coeff_monomial, and_comm]

theorem has_plane_model_of_coeff_heights {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {x y : K}
    {G : F[X][Y]} (h : IsPlaneModel x y G) {n : ℕ} (hn : TotalDegreeLE n G) {B : ℝ}
    (hB : ∀ i j, ht ((G.coeff j).coeff i) ≤ B) : HasPlaneModel2 F K n ((n + 1) ^ 2 * B) := by
  have := h.finite_dimensional
  have hirr : Irreducible G := by
    refine h.monic.irreducible_of_irreducible_map
      (aeval (AdjoinSimple.gen F x) : F[X] →ₐ[F] F⟮x⟯).toRingHom G ?_
    rw [← h.minpoly_eq_map_aeval]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  have hB0 : 0 ≤ B := (ht_nonneg _).trans (hB 0 0)
  have hcard : (Bivariate.equivMvPolynomial F G).support.card ≤ (n + 1) ^ 2 := by
    calc _ ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (fun m hm => ?_) fun m _ m' _ hmm => ?_
          · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, bivariate_equiv_coeff] at hm
            have := hn _ _ hm
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
            omega
          · simp only [Prod.mk.injEq] at hmm
            ext k
            fin_cases k
            exacts [hmm.1, hmm.2]
      _ = (n + 1) ^ 2 := by simp [sq]
  refine ⟨![x, y], Bivariate.equivMvPolynomial F G, ?_, (MulEquiv.irreducible_iff _).2 hirr, ?_, ?_, ?_⟩
  · rw [Matrix.range_cons_cons_empty]
    exact h.heightBound22
  · have hc : (MvPolynomial.aeval ![x, y]).comp
        (Bivariate.equivMvPolynomial F : F[X][Y] →ₐ[F] MvPolynomial (Fin 2) F) = aevalAeval x y := by
      ext <;> simp
    exact (DFunLike.congr_fun hc G).trans h.aeval_eq_zero
  · refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, bivariate_equiv_coeff] at hm
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    exact hn _ _ hm
  · calc _ ≤ ∑ _m ∈ (Bivariate.equivMvPolynomial F G).support, B :=
          Finset.sum_le_sum fun m _ => by rw [bivariate_equiv_coeff]; exact hB _ _
      _ ≤ (n + 1) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

private theorem HasPlaneModel2.mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel2 F K n B) (hB : B ≤ B') : HasPlaneModel2 F K n B' := by
  obtain ⟨z, G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, G, h1, h2, h3, h4, h5.trans hB⟩

private theorem plane_model_bound_of_fixed_chart {g d : ℕ} (hg : 2 ≤ g) {c : ℕ}
    (la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)) : ∃ C : ℝ,
      ∀ (X : Datum3 g d) (J : ℝ) (e : Fin (gridDimension g d) → X.K), X.IsHeightBoundedBasis J e →
        (∃ G, X.IsFourCanonicalChart e la G) → HasPlaneModel2 X.F X.K (8 * g - 8) (C * max 1 J) := by
  by_contra hcon
  push Not at hcon
  choose X J e he hG hno using fun n : ℕ => hcon n
  obtain ⟨G, -, -, hOrder7⟩ := exists_uniform_monic_plane_equation hg he hG
  obtain ⟨C0, -, hC⟩ := heightControlledRing.bivariate_coeff_height_bound G
  obtain ⟨o, ho⟩ := exists_nat_ge ((((8 * g - 8 : ℕ) : ℝ) + 1) ^ 2 * C0)
  refine hno o ((has_plane_model_of_coeff_heights (hOrder7 o).plane_model ((hOrder7 o).total_degree_le hg)
    fun i j => hC i j o).mono ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ho (zero_le_one.trans (le_max_left _ _))

theorem plane_model_bound_of_bounded_basis {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Datum3 g d) (J : ℝ) (e : Fin (gridDimension g d) → X.K), X.IsHeightBoundedBasis J e →
      HasPlaneModel2 X.F X.K (8 * g - 8) (C * max 1 J) := by
  choose C hC using fun la : Fin 3 → Fin (gridDimension g d) → Fin (8 * (8 * g - 8) ^ 4 + 1) =>
    plane_model_bound_of_fixed_chart hg la
  refine ⟨∑ la, max 0 (C la), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun X J e he => ?_⟩
  obtain ⟨la, -, G, -, hG, -⟩ := Datum3.exists_covering_chart_pair (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  refine (hC la X J e he ⟨G, hG⟩).mono (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _)))
  exact (le_max_right 0 (C la)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ la))

end ArithmeticCore.FrobeniusProjectiveFiltration
