/- Reading edition
Combines coefficient house estimates for polynomial operations, linear forms, and minors
to bound specialized relations and compare their explicit parameters with an eighth-power
budget.
-/

import P.ExplicitBounds.P.PolynomialCoefficientHouseBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore MvPolynomial WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

namespace WeightBudget
variable {σ : Type}

theorem coeff_norm_mul_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p * q) ≤ a * b :=
  (coeffHouseSum_mul_le p q).trans (mul_le_mul hp hq (coeffHouseSum_nonneg q) ((coeffHouseSum_nonneg p).trans
      hp))

theorem coeff_norm_add_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p + q) ≤ a + b :=
  (coeffHouseSum_add_le p q).trans (add_le_add hp hq)

theorem coeff_norm_sub_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p - q) ≤ a + b :=
  (coeffHouseSum_sub_le p q).trans (add_le_add hp hq)

theorem coeff_norm_pow_le_of_le {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : coeffHouseSum p ≤ a) (n : ℕ) :
    coeffHouseSum (p ^ n) ≤ a ^ n :=
  (coeffHouseSum_pow_le p n).trans (pow_le_pow_left₀ (coeffHouseSum_nonneg p) hp n)

theorem coeff_norm_x_pow_le_one (v : σ) (n : ℕ) : coeffHouseSum ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (coeff_norm_pow_le_of_le (coeffHouseSum_X_le v) n).trans (by rw [one_pow])

theorem coeff_norm_int_constant_le_exp_log_height (M : ℤ) : coeffHouseSum (C (M : 𝓞 F) : MvPolynomial σ (𝓞
    F)) ≤ Real.exp (ArithmeticCore.integerLogHeight M) := by
  rw [coeffHouseSum_C]
  exact house_intCast_le_exp_integerLogHeight M

end WeightBudget

theorem house_entry_le_matrix_house_bound {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixFamilyHouse B := by
  unfold matrixFamilyHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_matrix_house_bound {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ matrixFamilyHouse B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem linear_form_norm_le_mul_house_bound (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i :
    Fin N) (b : Fin (N - 1)) :
    coeffHouseSum (matrixRowLinearForm2 (𝓞 F) B f i b : MvPolynomial (MultiIndexPresentationVariable N q d r₁)
        (𝓞 F)) ≤ N * matrixFamilyHouse B := by
  unfold matrixRowLinearForm2
  refine (coeffHouseSum_sum_le _ _).trans ?_
  calc ∑ j : Fin N, coeffHouseSum (C (B f i j) * X (MultiIndexPresentationVariable.y b j) :
      MvPolynomial (MultiIndexPresentationVariable N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixFamilyHouse B * 1 := Finset.sum_le_sum fun j _ =>
        WeightBudget.coeff_norm_mul_le_of_le (by
            rw [coeffHouseSum_C]; exact house_entry_le_matrix_house_bound B f i j)
          (coeffHouseSum_X_le _)
    _ = N * matrixFamilyHouse B := by simp

private theorem minor_polynomial_norm_le_factorial (j : Fin N) :
    coeffHouseSum (signedMaximalMinor3 (𝓞 F) j : MvPolynomial (MultiIndexPresentationVariable N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold signedMaximalMinor3
  have h1 : coeffHouseSum ((-1 : MvPolynomial (MultiIndexPresentationVariable N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (WeightBudget.coeff_norm_pow_le_of_le (a := 1) (by
        rw [coeffHouseSum_neg]; exact coeffHouseSum_one_le) _).trans
      (by rw [one_pow])
  have h2 := coeffHouseSum_det_le (Matrix.of fun b i : Fin (N - 1) =>
    (X (MultiIndexPresentationVariable.y b (skipColumn j i)) : MvPolynomial (MultiIndexPresentationVariable N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact coeffHouseSum_X_le _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := WeightBudget.coeff_norm_mul_le_of_le h1 h2
    _ = _ := one_mul _

private theorem norm_X_mul_monomial_le_one (G : MatrixMultiIndex N q r₁ → ℕ) (g : MatrixMultiIndex N q r₁) :
    coeffHouseSum (X (MultiIndexPresentationVariable.A g) * productExceptIndex (𝓞 F) G g :
        MvPolynomial (MultiIndexPresentationVariable N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold productExceptIndex
  calc _ ≤ 1 * 1 := WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le _)
        ((coeffHouseSum_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => coeffHouseSum_nonneg _)
          (fun g' _ => WeightBudget.coeff_norm_x_pow_le_one _ _)))
    _ = 1 := one_mul 1

def polynomialCoeffBound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) * ((importedKappa20 N q t : ℝ) + 1) * matrixFamilyHouse B *
    Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q t) * Real.exp
        (ArithmeticCore.integerLogHeight M₀)

theorem polynomial_norm_le_twice_coeff_bound {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex :
    Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (hDegLe14 : shiftCoeff2 ≤ d) (j₁ j₂ : Fin N) (x : MultiIndexRelationIndex N q d (importedKappa5 N t)) :
    coeffHouseSum (specializedRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) ≤ 2 *
        polynomialCoeffBound N q d t B M M₀ := by
  have hH : 1 ≤ matrixFamilyHouse B := one_le_matrix_house_bound B
  have hOneLeExpHeightM : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M) := Real.one_le_exp (WeightBudget.integer_log_height_nonneg2 M)
  have hOneLeExpHeightMZero : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M₀) :=
      Real.one_le_exp (WeightBudget.integer_log_height_nonneg2 M₀)
  have hOneLeFactorial : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hNLeFactorial : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hTwoLeFactorial : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) hNLeFactorial
  have hPredFactorialLe : ((N - 1).factorial : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) := one_le_pow₀ (by linarith)
  have hdPowLeSuccPow : (d : ℝ) ^ (importedKappa13 N q d t) ≤ ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) :=
    (pow_le_pow_left₀ hdNonneg (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hSuccLeSuccPow : (shiftCoeff2 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) :=
    (by have : (shiftCoeff2 : ℝ) ≤ d := by exact_mod_cast hDegLe14
        linarith : (shiftCoeff2 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hKappaTwentyNonneg : (0 : ℝ) ≤ importedKappa20 N q t := Nat.cast_nonneg _
  have hOneLeKappaTwentySucc : (1 : ℝ) ≤ (importedKappa20 N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t) ≤ Real.exp
      (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q t) :=
    pow_le_pow_right₀ hOneLeExpHeightM (Nat.le_add_right _ _)
  have hMg : Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa15 N q t) ≤ Real.exp
      (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q t) :=
    pow_le_pow_right₀ hOneLeExpHeightM (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q t) :=
      one_le_pow₀ hOneLeExpHeightM
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) → a₃ ≤ (importedKappa20 N q t : ℝ) + 1 →
      a₄ ≤ matrixFamilyHouse B → a₅ ≤ Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q
          t) → a₆ ≤ Real.exp (ArithmeticCore.integerLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ polynomialCoeffBound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ kFive kSix
    unfold polynomialCoeffBound
    gcongr
  have hP1 : 1 ≤ polynomialCoeffBound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
        zero_le_one
      hOneLeFactorial hD1 hOneLeKappaTwentySucc hH hM1 hOneLeExpHeightMZero
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show coeffHouseSum (X (MultiIndexPresentationVariable.n ρ i b) - X (MultiIndexPresentationVariable.f670928 ρ) *
      matrixRowLinearForm2 (𝓞 F) B (matrixIndex ρ) i b : MvPolynomial
      (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeff_norm_sub_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.n ρ i b :
        MultiIndexPresentationVariable N q
        d (importedKappa5 N t)))
      (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.f670928 ρ :
          MultiIndexPresentationVariable N q d (importedKappa5 N
          t)))
        (linear_form_norm_le_mul_house_bound (d := d) (r₁ := importedKappa5 N t) B (matrixIndex ρ) i b))
    have := hP N 1 1 (matrixFamilyHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith)
        zero_le_one
      zero_le_one hNLeFactorial hD1 hOneLeKappaTwentySucc le_rfl hM1 hOneLeExpHeightMZero
    exact hb.trans (by nlinarith)
  · show coeffHouseSum (X (MultiIndexPresentationVariable.n' ρ) - X (MultiIndexPresentationVariable.f670928 ρ) *
      X MultiIndexPresentationVariable.firstSingleton : MvPolynomial (MultiIndexPresentationVariable N q d
      (importedKappa5 N
      t)) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeff_norm_sub_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.n' ρ :
        MultiIndexPresentationVariable N q d
        (importedKappa5 N t)))
      (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.f670928 ρ :
          MultiIndexPresentationVariable N q d (importedKappa5 N
          t)))
        (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.firstSingleton :
            MultiIndexPresentationVariable N q d (importedKappa5 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show coeffHouseSum (X MultiIndexPresentationVariable.energy - (∑ ρ : Fin d,
        X (MultiIndexPresentationVariable.f670928 ρ)) ^ importedKappa13 N q d t *
        X MultiIndexPresentationVariable.firstSingleton :
        MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ ρ : Fin d, X (MultiIndexPresentationVariable.f670928 ρ) :
          MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞
          F)) ≤ d :=
        (coeffHouseSum_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => coeffHouseSum_X_le _).trans (by
            simp))
      have hb := WeightBudget.coeff_norm_sub_le_of_le (coeffHouseSum_X_le (F :=
          F) (MultiIndexPresentationVariable.energy : MultiIndexPresentationVariable N q d
          (importedKappa5 N t)))
        (WeightBudget.coeff_norm_mul_le_of_le (WeightBudget.coeff_norm_pow_le_of_le hs (importedKappa13 N q d t))
          (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.firstSingleton :
              MultiIndexPresentationVariable N q d (importedKappa5 N t))))
      have := hP 1 ((d : ℝ) ^ importedKappa13 N q d t) 1 1 1 1 zero_le_one (pow_nonneg
          hdNonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one hOneLeFactorial hdPowLeSuccPow hOneLeKappaTwentySucc hH hM1 hOneLeExpHeightMZero
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (X MultiIndexPresentationVariable.squareInterp - X MultiIndexPresentationVariable.energy * ∏ g :
        MatrixMultiIndex N q (importedKappa5 N t), X (MultiIndexPresentationVariable.u g) ^
        multiIndexProductExponent N q t g :
        MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hp : coeffHouseSum (∏ g : MatrixMultiIndex N q (importedKappa5 N t),
          X (MultiIndexPresentationVariable.u g) ^ multiIndexProductExponent N q t g :
          MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ 1 :=
        (coeffHouseSum_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => coeffHouseSum_nonneg _)
          (fun g _ => WeightBudget.coeff_norm_x_pow_le_one _ _))
      have hb := WeightBudget.coeff_norm_sub_le_of_le (coeffHouseSum_X_le (F :=
          F) (MultiIndexPresentationVariable.squareInterp : MultiIndexPresentationVariable N q d
          (importedKappa5 N t)))
        (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.energy :
            MultiIndexPresentationVariable N q d (importedKappa5 N
            t))) hp)
      exact hb.trans (by nlinarith)
  · show coeffHouseSum (C (M : 𝓞 F) ^ importedKappa5 N t * matrixRowLinearForm2 (𝓞 F) B g.1 i b -
      X (MultiIndexPresentationVariable.u g) ^ (g.2 i : ℕ) * X (MultiIndexPresentationVariable.y' g i b) :
          MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞
          F)) ≤ _
    have hb := WeightBudget.coeff_norm_sub_le_of_le
      (WeightBudget.coeff_norm_mul_le_of_le (WeightBudget.coeff_norm_pow_le_of_le
        (WeightBudget.coeff_norm_int_constant_le_exp_log_height (σ := MultiIndexPresentationVariable N q d
            (importedKappa5 N t)) M) (importedKappa5 N t))
        (linear_form_norm_le_mul_house_bound (d := d) (r₁ := importedKappa5 N t) B g.1 i b))
      (WeightBudget.coeff_norm_mul_le_of_le
        (WeightBudget.coeff_norm_x_pow_le_one (F := F) (MultiIndexPresentationVariable.u g :
            MultiIndexPresentationVariable N q d (importedKappa5 N t)) (g.2 i : ℕ))
        (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.y' g i b : MultiIndexPresentationVariable N q d
            (importedKappa5 N t))))
    have := hP N 1 1 (matrixFamilyHouse B) (Real.exp (ArithmeticCore.integerLogHeight M) ^ importedKappa5 N
        t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one hNLeFactorial hD1 hOneLeKappaTwentySucc le_rfl hMr hOneLeExpHeightMZero
    have e : Real.exp (ArithmeticCore.integerLogHeight M) ^ importedKappa5 N t * (N * matrixFamilyHouse B) =
        (N : ℝ) * 1 * 1 * matrixFamilyHouse B * Real.exp (ArithmeticCore.integerLogHeight M) ^ importedKappa5 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show coeffHouseSum ((∑ g : MatrixMultiIndex N q (importedKappa5 N t), X (MultiIndexPresentationVariable.A g) *
        productExceptIndex (𝓞 F) (multiIndexProductExponent N q t) g) -
        C (M : 𝓞 F) ^ importedKappa15 N q t : MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ g : MatrixMultiIndex N q (importedKappa5 N t), X (MultiIndexPresentationVariable.A g) *
          productExceptIndex (𝓞 F) (multiIndexProductExponent N q t)
          g :
          MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ importedKappa20 N q t :=
        (coeffHouseSum_sum_le _ _).trans ((Finset.sum_le_sum fun g _ =>
            norm_X_mul_monomial_le_one _ _).trans
          (by simp [importedKappa20, MatrixMultiIndex, Fintype.card_prod, Fintype.card_fun]))
      have hb := WeightBudget.coeff_norm_sub_le_of_le hs (WeightBudget.coeff_norm_pow_le_of_le
        (WeightBudget.coeff_norm_int_constant_le_exp_log_height (σ := MultiIndexPresentationVariable N q d
            (importedKappa5 N t)) M) (importedKappa15 N q t))
      have h1 := hP 1 1 (importedKappa20 N q t) 1 1 1 zero_le_one zero_le_one hKappaTwentyNonneg zero_le_one zero_le_one
          zero_le_one
        hOneLeFactorial hD1 (by linarith) hH hM1 hOneLeExpHeightMZero
      have h2 := hP 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M) ^ importedKappa15 N q
          t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hOneLeFactorial hD1 hOneLeKappaTwentySucc hH hMg hOneLeExpHeightMZero
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * signedMaximalMinor3 (𝓞 F) j₁ - X MultiIndexPresentationVariable.g *
        X MultiIndexPresentationVariable.a : MvPolynomial (MultiIndexPresentationVariable N q
        d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeff_norm_sub_le_of_le
        (WeightBudget.coeff_norm_mul_le_of_le (WeightBudget.coeff_norm_int_constant_le_exp_log_height (σ :=
            MultiIndexPresentationVariable N q d (importedKappa5
            N t)) M₀)
          (minor_polynomial_norm_le_factorial (F := F) (q := q) (d := d) (r₁ := importedKappa5 N t) j₁))
        (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.g :
            MultiIndexPresentationVariable N q d (importedKappa5 N t)))
          (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.a : MultiIndexPresentationVariable N q d (importedKappa5 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight
          M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hPredFactorialLe hD1 hOneLeKappaTwentySucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * (signedMaximalMinor3 (𝓞 F) j₂ + C (shiftCoeff2 : 𝓞 F) * signedMaximalMinor3 (𝓞 F) j₁) -
        X MultiIndexPresentationVariable.g * X MultiIndexPresentationVariable.fifthSingleton :
            MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hx := WeightBudget.coeff_norm_add_le_of_le (minor_polynomial_norm_le_factorial (F := F) (q := q) (d := d)
          (r₁ := importedKappa5 N t) j₂)
        (WeightBudget.coeff_norm_mul_le_of_le (p := (C (shiftCoeff2 : 𝓞 F) :
            MvPolynomial (MultiIndexPresentationVariable N q d (importedKappa5 N
            t)) (𝓞 F))) (a := (shiftCoeff2 : ℝ))
          (by rw [coeffHouseSum_C]; exact house_nat_cast_le (F := F) shiftCoeff2)
          (minor_polynomial_norm_le_factorial (F := F) (q := q) (d := d) (r₁ := importedKappa5 N t) j₁))
      have hb := WeightBudget.coeff_norm_sub_le_of_le
        (WeightBudget.coeff_norm_mul_le_of_le (WeightBudget.coeff_norm_int_constant_le_exp_log_height (σ :=
            MultiIndexPresentationVariable N q d (importedKappa5
            N t)) M₀) hx)
        (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.g :
            MultiIndexPresentationVariable N q d (importedKappa5 N t)))
          (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.fifthSingleton :
              MultiIndexPresentationVariable N q d (importedKappa5 N t))))
      have := hP ((N - 1).factorial) ((shiftCoeff2 : ℝ) + 1) 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight
          M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le hPredFactorialLe hSuccLeSuccPow hOneLeKappaTwentySucc hH
            hM1 le_rfl
      have e : Real.exp (ArithmeticCore.integerLogHeight M₀) * (((N - 1).factorial : ℝ) + (shiftCoeff2 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((shiftCoeff2 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (ArithmeticCore.integerLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show coeffHouseSum (X MultiIndexPresentationVariable.seventhSingleton * X MultiIndexPresentationVariable.a +
        X MultiIndexPresentationVariable.eighthSingleton * X MultiIndexPresentationVariable.fifthSingleton -
        C (M₀ : 𝓞 F) : MvPolynomial
        (MultiIndexPresentationVariable N q d (importedKappa5 N t)) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeff_norm_sub_le_of_le (WeightBudget.coeff_norm_add_le_of_le
          (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F :=
              F) (MultiIndexPresentationVariable.seventhSingleton : MultiIndexPresentationVariable N q d (importedKappa5 N
              t)))
            (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.a : MultiIndexPresentationVariable N q d (importedKappa5 N t))))
          (WeightBudget.coeff_norm_mul_le_of_le (coeffHouseSum_X_le (F :=
              F) (MultiIndexPresentationVariable.eighthSingleton : MultiIndexPresentationVariable N q d (importedKappa5 N
              t)))
            (coeffHouseSum_X_le (F := F) (MultiIndexPresentationVariable.fifthSingleton :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)))))
        (WeightBudget.coeff_norm_int_constant_le_exp_log_height (σ := MultiIndexPresentationVariable N q d (importedKappa5 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (ArithmeticCore.integerLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one
          zero_le_one
        (Real.exp_pos _).le hTwoLeFactorial hD1 hOneLeKappaTwentySucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem twice_coeff_bound_le_exp {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (M M₀ : ℤ) :
    2 * polynomialCoeffBound N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((importedKappa13 N q d t + 1 : ℕ) : ℝ) * d +
      (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * importedKappa5 N t) + Real.log (matrixFamilyHouse B) +
      ((importedKappa5 N t + importedKappa15 N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M +
          ArithmeticCore.integerLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialLeExpSq : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) ≤ Real.exp (((importedKappa13 N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ importedKappa6 N q := by
    have hqSuccLeProduct : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt hqSuccLeProduct (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (importedKappa20 N q t : ℝ) + 1 ≤ Real.exp (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * importedKappa5 N t) := by
    have hr : ((importedKappa5 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * importedKappa5 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (importedKappa5 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((importedKappa5 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (importedKappa5 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((importedKappa6 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ importedKappa6 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ importedKappa6 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (importedKappa20 N q t : ℝ) = q * ((importedKappa5 N t : ℝ) + 1) ^ N := by
        unfold importedKappa20; push_cast; ring
    rw [hn, Real.exp_add]
    have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((importedKappa5 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((importedKappa5 N t : ℝ) + 1) ^ N := by
           nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : matrixFamilyHouse B ≤ Real.exp (Real.log (matrixFamilyHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrix_house_bound B))).ge
  have hBValueNonneg : 0 ≤ matrixFamilyHouse B := le_trans zero_le_one (one_le_matrix_house_bound B)
  have hMk : Real.exp (ArithmeticCore.integerLogHeight M) ^ (importedKappa5 N t + importedKappa15 N q t) =
      Real.exp (((importedKappa5 N t + importedKappa15 N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) := (Real.exp_nat_mul _ _).symm
  unfold polynomialCoeffBound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (importedKappa13 N q d t + 1) * ((importedKappa20 N q t : ℝ) + 1) *
         matrixFamilyHouse B *
        Real.exp (((importedKappa5 N t + importedKappa15 N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) *
            Real.exp (ArithmeticCore.integerLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((importedKappa13 N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * importedKappa5 N t) * Real.exp (Real.log (matrixFamilyHouse
            B)) *
        Real.exp (((importedKappa5 N t + importedKappa15 N q t : ℕ) : ℝ) * ArithmeticCore.integerLogHeight M) *
            Real.exp (ArithmeticCore.integerLogHeight M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def importedKappa22Base (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + importedKappa10 N q t + importedKappa5 N t + importedKappa11 N q d t + importedKappa12 N q d t +
      importedKappa13 N q d t + importedKappa15 N q t +
    importedKappa14 N q d t + importedKappa16 N q d t + importedKappa17 N q d t u + importedKappa18 N q d t u (d +
        1) + importedKappa19 N q d t u (d +
        1) +
    importedKappa21 N q d t + importedKappa20 N q t + 10

theorem imported_kappa22_eq_pow_eight (N q d t u : ℕ) : importedKappa22 N q d t u = importedKappa22Base N q d t u ^ 8 := rfl

theorem imported_kappa22_base_lower_bounds (N q d t u : ℕ) :
    N ≤ importedKappa22Base N q d t u ∧ q ≤ importedKappa22Base N q d t u ∧ d ≤ importedKappa22Base N q d t u ∧
        importedKappa11 N q d t ≤ importedKappa22Base N q
        d t u ∧
      importedKappa13 N q d t ≤ importedKappa22Base N q d t u ∧ importedKappa21 N q d t ≤ importedKappa22Base N q d t u ∧
          10 ≤ importedKappa22Base N q d t u := by
  unfold importedKappa22Base
  omega

theorem twenty_mul_pow_four_le_imported_kappa22 (N q d t u : ℕ) : 20 * importedKappa22Base N q d t u ^ 4 ≤ importedKappa22 N q d t u := by
  rw [imported_kappa22_eq_pow_eight]
  have h := (imported_kappa22_base_lower_bounds N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ importedKappa22Base N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * importedKappa22Base N q d t u ^ 4 ≤ importedKappa22Base N q d t u ^ 4 * importedKappa22Base N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = importedKappa22Base N q d t u ^ 8 := by ring

end Field
end ArithBounds.SubspaceTheorem2
