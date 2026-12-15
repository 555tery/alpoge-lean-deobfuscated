/- Reading edition
Proves coefficient, degree, congruence, reconstruction and evaluation facts for bivariate
grid polynomials, together with coordinate swap lemmas for irreducibility and divisibility
and transcendence of nonconstant elements.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
noncomputable section
namespace ArithmeticCore.Vojta.PlaneCurveDerivatives
open MvPolynomial
open scoped Classical

theorem eq_algebraMap_of_isAlgebraic {K : Type} [Field K] [Algebra ℂ K] {x : K} (hx : IsAlgebraic ℂ x) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  have hi : IsIntegral ℂ x := hx.isIntegral
  have h : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have hm : (minpoly ℂ x).leadingCoeff = 1 := (minpoly.monic hi).leadingCoeff
  have : Polynomial.aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hm, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at this
  exact ⟨-(minpoly ℂ x).coeff 0, by rw [map_neg]; exact this⟩

theorem transcendental_of_ne_const {K : Type} [Field K] [Algebra ℂ K] {x : K}
    (h : ∀ c : ℂ, x ≠ algebraMap ℂ K c) : Transcendental ℂ x := fun ha =>
  let ⟨c, hc⟩ := eq_algebraMap_of_isAlgebraic ha; h c hc

theorem aeval_pair_eq_eval_fin_succ_equiv {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] f = ((finSuccEquiv ℂ 1) f).eval₂ (aeval fun _ : Fin 1 => b).toRingHom a := by
  have : (aeval ![a, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K).toRingHom =
      (Polynomial.eval₂RingHom (aeval fun _ : Fin 1 => b).toRingHom a).comp
        (finSuccEquiv ℂ 1).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := RingHom.congr_fun (finSuccEquiv_comp_C_eq_C (R := ℂ) 1) r
      have h2 : (finSuccEquiv ℂ 1) (C r) = Polynomial.C (C r) := by
        rw [← h1]; simp
      simp [h2]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · obtain rfl := Subsingleton.elim j 0
        have hX : (finSuccEquiv ℂ 1) (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        simp [hX]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* K => φ f) this

abbrev swapVariables2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_rename_swap {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename swapVariables2 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ swapVariables2 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducible_rename_swap {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename swapVariables2 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ swapVariables2).toMulEquiv).2 hG

theorem rename_swap_twice (f : MvPolynomial (Fin 2) ℂ) : rename swapVariables2 (rename swapVariables2 f) = f := by
  rw [rename_rename]
  have : (swapVariables2 ∘ swapVariables2 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem dvd_of_rename_swap_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : rename swapVariables2 G ∣ rename swapVariables2 H) : G ∣ H := by
  have := map_dvd (rename swapVariables2 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [rename_swap_twice, rename_swap_twice] at this

theorem fin_two_eta {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem X_one_sub_C_ne_zero (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem degree_of_zero_X_one_sub_C (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem degree_of_le_of_dvd2 {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

theorem C_mul_X_pow_mul_X_pow_eq_monomial (a : ℂ) (i j : ℕ) : (C a * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
  simp [X_pow_eq_monomial, C_mul_monomial]

theorem single_add_single_eq_iff (i j : ℕ) (s : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j = s ↔ i = s 0 ∧ j = s 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩
    ext k; fin_cases k <;> simp

theorem coeff_box_polynomial (D : ℕ) (y : ℕ × ℕ → ℂ) (s : Fin 2 →₀ ℕ) :
    (coordinateForm D y).coeff s = if s 0 ≤ D ∧ s 1 ≤ D then y (s 0, s 1) else 0 := by
  simp only [coordinateForm, coeff_sum, C_mul_X_pow_mul_X_pow_eq_monomial, coeff_monomial, single_add_single_eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single (s 0, s 1)]
    · simp
    · rintro ⟨i, j⟩ _ hNonzero
      rw [if_neg]
      rintro ⟨rfl, rfl⟩; exact hNonzero rfl
    · intro hn; exfalso; apply hn
      simp only [Finset.mem_product, Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hm
    simp only [Finset.mem_product, Finset.mem_range] at hm
    rw [if_neg]
    rintro ⟨rfl, rfl⟩; exact h ⟨by omega, by omega⟩

theorem gridPoly_congr {D : ℕ} {y y' : ℕ × ℕ → ℂ} (h : ∀ i j, i ≤ D → j ≤ D → y (i, j) = y' (i, j)) :
    coordinateForm D y = coordinateForm D y' := by
  ext s; rw [coeff_box_polynomial, coeff_box_polynomial]; split_ifs with hs
  · exact h _ _ hs.1 hs.2
  · rfl

theorem equiv_fun_on_finite_symm_pair (s : Fin 2 →₀ ℕ) : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by
  ext k; fin_cases k <;> rfl

theorem hMuSurj (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h : ∀ j, p.degreeOf j ≤ D) :
    coordinateForm D (fun m => p.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p := by
  ext s
  rw [coeff_box_polynomial]
  split_ifs with hs
  · simp only [equiv_fun_on_finite_symm_pair]
  · symm
    by_contra hNonzero
    have hmem : s ∈ p.support := mem_support_iff.2 hNonzero
    apply hs
    exact ⟨(monomial_le_degreeOf 0 hmem).trans (h 0), (monomial_le_degreeOf 1 hmem).trans (h 1)⟩

theorem gridPoly_degreeOf_le (D : ℕ) (y : ℕ × ℕ → ℂ) (j : Fin 2) : (coordinateForm D y).degreeOf j ≤ D := by
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff, coeff_box_polynomial] at hs
  split_ifs at hs with h
  · fin_cases j
    · exact h.1
    · exact h.2
  · exact absurd rfl hs

theorem eval_zero_gridPoly (D : ℕ) (y : ℕ × ℕ → ℂ) : eval 0 (coordinateForm D y) = y (0, 0) := by
  rw [MvPolynomial.eval_zero, constantCoeff_eq, coeff_box_polynomial]
  simp

end ArithmeticCore.Vojta.PlaneCurveDerivatives
