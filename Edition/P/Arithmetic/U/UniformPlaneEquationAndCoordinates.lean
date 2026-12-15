/- Reading edition
Uses homogeneous linear forms and monomial spans to construct a common monic plane
equation over the height-controlled ring and express normalized coordinates as rational
functions.
-/

module
public import P.Arithmetic.F.FourCanonicalChartDescentAndCover
public import P.Arithmetic.H.HeightControlledSpanCoefficients
public import P.Arithmetic.H.HeightControlledRationalFunctionRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

section Approximation3

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev TriangularIndex (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def finiteCoeffLinearForm (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def homogeneousMonomial (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : TriangularIndex n) : MvPolynomial α R :=
  finiteCoeffLinearForm (la 1) ^ (p.1.1 : ℕ) * finiteCoeffLinearForm (la 2) ^ (p.1.2 : ℕ) * finiteCoeffLinearForm
      (la 0) ^ (n - p.1.1 - p.1.2)

private def homogeneousSubstitution3 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * finiteCoeffLinearForm (la 1) ^ i * finiteCoeffLinearForm (la 2) ^ j *
        finiteCoeffLinearForm (la 0) ^ (d - i - j)

private def lowerTerms {n : ℕ} (f : TriangularIndex n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem linear_form_homogeneous2 (l : α → Fin (c + 1)) :
    (finiteCoeffLinearForm l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem homogeneous_monomial_degree (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : TriangularIndex n) :
    (homogeneousMonomial la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((linear_form_homogeneous2 (R := R) (la 1)).pow p.1.1).mul
    ((linear_form_homogeneous2 (la 2)).pow p.1.2)).mul ((linear_form_homogeneous2 (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem homogeneous_substitution_degree (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (homogeneousSubstitution3 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((linear_form_homogeneous2 (R := R) (la 1)).pow i)).mul ((linear_form_homogeneous2 (la 2)).pow j)).mul
        ((linear_form_homogeneous2 (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem lower_terms_degree_lt {n : ℕ} (f : TriangularIndex n → R) : (lowerTerms f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem lower_terms_total_degree_le {n : ℕ} (f : TriangularIndex n → R) : TotalDegreeLE n (lowerTerms f) :=
  TotalDegreeLE.sum2 _ fun p _ => ((total_degree_le_C (natDegree_C_mul_X_pow_le _ _)).mul (total_degree_le_Y.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem Y_pow_total_degree_le (n : ℕ) : TotalDegreeLE n (Y ^ n : R[X][Y]) :=
  ((total_degree_le_Y (R := R)).pow n).mono (by simp)

private theorem map_lower_terms {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : TriangularIndex n → R) :
    (lowerTerms f).map (mapRingHom φ) = lowerTerms (φ ∘ f) := by
  simp [lowerTerms, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem aeval_map_linear_form (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((finiteCoeffLinearForm l : MvPolynomial α R).map φ) = evalLinearForm e l := by
  simp [finiteCoeffLinearForm, evalLinearForm]

private theorem aeval_map_homogeneous_monomial (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n :
    ℕ} (p : TriangularIndex n) :
    MvPolynomial.aeval e ((homogeneousMonomial la n p : MvPolynomial α R).map φ) =
      evalLinearTriple e la 1 ^ (p.1.1 : ℕ) * evalLinearTriple e la 2 ^ (p.1.2 : ℕ) * evalLinearTriple e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [homogeneousMonomial, aeval_map_linear_form, evalLinearTriple]

private theorem aeval_map_homogeneous_substitution (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((homogeneousSubstitution3 la d q).map φ) =
      homogeneousEval4 d (q.map (mapRingHom φ)) (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2) := by
  simp [homogeneousSubstitution3, homogeneousEval4, aeval_map_linear_form, evalLinearTriple, Polynomial.coeff_map]

private theorem homogeneous_eval_mem_monomial_span {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    homogeneousEval4 n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : TriangularIndex n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem scaled_aeval_lower_terms {n : ℕ} (f : TriangularIndex n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (chartX s) (chartY s) (lowerTerms f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [lowerTerms, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, chartX,
    chartY, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem mul_pow_eq_mul_div {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end Approximation3

variable {g d : ℕ} {Ω : Type} {X : Ω → Datum3 g d} {J : Ω → ℝ} {e : ∀ o, Fin (gridDimension g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)}

theorem exists_uniform_monic_plane_equation (hg : 2 ≤ g) (he : ∀ o, (X o).IsHeightBoundedBasis (J o) (e o))
    (h : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G) :
    ∃ G : (heightControlledRing (fun o => (X o).F) J)[X][Y], G.Monic ∧ TotalDegreeLE (8 * g - 8) G ∧
      ∀ o, (X o).IsFourCanonicalChart (e o) la (G.map (mapRingHom (heightControlledRing.value2 o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, evalLinearTriple (e o) la 0 ≠ 0 := fun o => (hG₀ o).ne_zero_of_ne_zero.1
  have hEstimate20 : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).natDegree_eq3 hg
  have hDegree : ∀ o, TotalDegreeLE n (G₀ o) := fun o => hn ▸ (hG₀ o).total_degree_le hg
  have hΨ : (-(finiteCoeffLinearForm (R := heightControlledRing (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((linear_form_homogeneous2 (R := heightControlledRing (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := heightControlledRing.exists_bounded_height_combination e (fun o => hn ▸ (he o).sizeBound7)
    (fun p : TriangularIndex n => homogeneousMonomial la n p) _ (fun p => homogeneous_monomial_degree la p) hΨ (fun o => by
      have hP := (hG₀ o).plane_model
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← hEstimate20 o, hP.monic.coeff_natDegree, sub_self]
      have heq : homogeneousEval4 n (G₀ o - Y ^ n) (evalLinearTriple (e o) la 0) (evalLinearTriple (e o) la 1)
          (evalLinearTriple (e o) la 2) =
          -(evalLinearTriple (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [chartX, chartY] at h0
        rw [((hDegree o).sub2 (Y_pow_total_degree_le n)).homogeneous_eval_eq_pow_mul_aeval_aeval (hs0 o),
            map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have hWitness : MvPolynomial.aeval (e o) ((-(finiteCoeffLinearForm (R := heightControlledRing (fun o =>
          (X o).F) J) (la 2) ^ n)).map (heightControlledRing.value2 o)) =
          -(evalLinearTriple (e o) la 2 ^ n) := by
        simp [aeval_map_linear_form, evalLinearTriple]
      simp only [aeval_map_homogeneous_monomial]
      rw [hWitness, ← heq]
      exact homogeneous_eval_mem_monomial_span _ hq _)
  refine ⟨Y ^ n + lowerTerms c, monic_X_pow_add (lower_terms_degree_lt c), (Y_pow_total_degree_le n).add
      (lower_terms_total_degree_le c), fun o => ?_⟩
  have hP := (hG₀ o).plane_model
  have hMapEq12 : (Y ^ n + lowerTerms c).map (mapRingHom (heightControlledRing.value2 o)) =
      Y ^ n + lowerTerms fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_lower_terms]
    rfl
  rw [hMapEq12]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.eq_zero_of_degree_lt_of_eval_zero ?_ ?_
  · have hNonzero := hP.monic.ne_zero
    have hdeg : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree hNonzero, hEstimate20 o, degree_X_pow]) hNonzero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree hNonzero, hEstimate20 o] at this
    rw [hEstimate20 o, show Y ^ n + lowerTerms (fun p => (c p).1 o) - G₀ o =
      lowerTerms (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (lower_terms_degree_lt _) hdeg)
  · have key := scaled_aeval_lower_terms (fun p => (c p).1 o) _ (hs0 o)
    have hSelection := hc o
    simp only [map_neg, map_pow, aeval_map_linear_form, aeval_map_homogeneous_monomial] at hSelection
    rw [← hSelection] at key
    have h1 : evalLinearTriple (e o) la 0 ^ n * aevalAeval (chartX (evalLinearTriple (e o) la)) (chartY (evalLinearTriple (e o) la))
        (Y ^ n + lowerTerms fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, chartY, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [evalLinearTriple]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem normalized_coord_mem_chart_ring (hg : 2 ≤ g) (he : ∀ o, (X o).IsHeightBoundedBasis (J o) (e o))
    (h : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G) (a : Fin (gridDimension g d)) :
    (fun o => e o a / evalLinearTriple (e o) la 0) ∈ rationalFamilyRing (fun o => (X o).F) J
      (fun o => chartX (evalLinearTriple (e o) la)) fun o => chartY (evalLinearTriple (e o) la) := by
  classical
  obtain ⟨G, -, hGAux4, hG⟩ := exists_uniform_monic_plane_equation hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at hGAux4
  have hs0 : ∀ o, evalLinearTriple (e o) la 0 ≠ 0 := fun o => (hG o).ne_zero_of_ne_zero.1
  have hVal2 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * homogeneousSubstitution3 la (n - 1) (derivative G)).map
      (heightControlledRing.value2 o)) = evalLinearTriple (e o) la 0 ^ n * (e o a / evalLinearTriple (e o) la 0 *
        aevalAeval (chartX (evalLinearTriple (e o) la)) (chartY (evalLinearTriple (e o) la))
          (derivative (G.map (mapRingHom (heightControlledRing.value2 o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [aeval_map_homogeneous_substitution, ← derivative_map,
      ((hGAux4.map _).derivative2).homogeneous_eval_eq_pow_mul_aeval_aeval (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact mul_pow_eq_mul_div (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * homogeneousSubstitution3 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (homogeneous_substitution_degree la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := heightControlledRing.exists_bounded_height_combination e (fun o => hn ▸ (he o).sizeBound7)
    (fun p : TriangularIndex n => homogeneousMonomial la n p) _ (fun p => homogeneous_monomial_degree la p) hΨ (fun o => by
      obtain ⟨A, hAConditions, hApprox, hA⟩ := (hG o).exists_bounded_numerator_for_section hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at hAConditions hApprox
      rw [hVal2, hA]
      simp only [chartX, chartY]
      rw [← hApprox.homogeneous_eval_eq_pow_mul_aeval_aeval (hs0 o)]
      simpa only [aeval_map_homogeneous_monomial, evalLinearTriple] using
        homogeneous_eval_mem_monomial_span A (coeff_eq_zero_of_degree_lt hAConditions) (evalLinearTriple (e o) la))
  refine ⟨lowerTerms c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [evalBivariateAt_eq, ← derivative_map]
    exact (hG o).ne_zero_of_ne_zero.2.1
  · rw [evalBivariateAt_eq, evalBivariateAt_eq, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← hVal2, hc o, map_lower_terms, scaled_aeval_lower_terms _ _ (hs0 o)]
    simp only [aeval_map_homogeneous_monomial]
    rfl

theorem chart_ratios_mem_chart_ring (hg : 2 ≤ g) (he : ∀ o, (X o).IsHeightBoundedBasis (J o) (e o))
    (h : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (gridDimension g d) → Fin (c' + 1)) :
    (fun o => chartX (evalLinearTriple (e o) la')) ∈ rationalFamilyRing (fun o => (X o).F) J
        (fun o => chartX (evalLinearTriple (e o) la)) (fun o => chartY (evalLinearTriple (e o) la)) ∧
      (fun o => chartY (evalLinearTriple (e o) la')) ∈ rationalFamilyRing (fun o => (X o).F) J
        (fun o => chartX (evalLinearTriple (e o) la)) fun o => chartY (evalLinearTriple (e o) la) := by
  have hs0 : ∀ o, evalLinearTriple (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.ne_zero_of_ne_zero.1
  have hw : ∀ k, (fun o => evalLinearTriple (e o) la' k / evalLinearTriple (e o) la 0) ∈ rationalFamilyRing
      (fun o => (X o).F) J (fun o => chartX (evalLinearTriple (e o) la)) (fun o => chartY (evalLinearTriple (e o) la)) := by
    intro k
    have : (fun o => evalLinearTriple (e o) la' k / evalLinearTriple (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / evalLinearTriple (e o) la 0 := by
      funext o
      simp [evalLinearTriple, evalLinearForm, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (normalized_coord_mem_chart_ring hg he h a)
  have hq : ∀ k k', (fun o => evalLinearTriple (e o) la' k / evalLinearTriple (e o) la' k') =
      fun o => evalLinearTriple (e o) la' k / evalLinearTriple (e o) la 0 / (evalLinearTriple (e o) la' k' /
          evalLinearTriple (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [chartX, hq] using rationalFamilyRing.div_mem_regularSubalgebra (hw 1) (hw 0),
    by simpa only [chartY, hq] using rationalFamilyRing.div_mem_regularSubalgebra (hw 2) (hw 0)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
