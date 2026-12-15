/- Reading edition
Bounds sums of coefficient houses for specialized polynomial relations using matrix and
minor estimates and derives an exponential bound in terms of integer heights.
-/

module
public import P.Roth.P.PolynomialCoefficientHouseEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore MvPolynomial WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

namespace WeightBudget
variable {σ : Type}

theorem coeffHouseSum_mul_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p * q) ≤ a * b :=
  (coeff_house_sum_mul_le3 p q).trans (mul_le_mul hp hq (coeff_house_sum_nonneg2 q) ((coeff_house_sum_nonneg2 p).trans hp))

theorem coeffHouseSum_add_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p + q) ≤ a + b :=
  (coeff_house_sum_add_le3 p q).trans (add_le_add hp hq)

theorem coeffHouseSum_sub_le_of_le {p q : MvPolynomial σ (𝓞 F)} {a b : ℝ} (hp : coeffHouseSum p ≤ a)
    (hq : coeffHouseSum q ≤ b) : coeffHouseSum (p - q) ≤ a + b :=
  (coeff_house_sum_sub_le2 p q).trans (add_le_add hp hq)

theorem coeffHouseSum_pow_le_of_le {p : MvPolynomial σ (𝓞 F)} {a : ℝ} (hp : coeffHouseSum p ≤ a) (n : ℕ) :
    coeffHouseSum (p ^ n) ≤ a ^ n :=
  (coeff_house_sum_pow_le3 p n).trans (pow_le_pow_left₀ (coeff_house_sum_nonneg2 p) hp n)

theorem coeffHouseSum_X_pow_le_one (v : σ) (n : ℕ) : coeffHouseSum ((X v : MvPolynomial σ (𝓞 F)) ^ n) ≤ 1 :=
  (coeffHouseSum_pow_le_of_le (coeffHouseSum_X_le_one v) n).trans (by rw [one_pow])

theorem coeffHouseSum_C_intCast_le_exp_height (M : ℤ) : coeffHouseSum (C (M : 𝓞 F) : MvPolynomial σ (𝓞 F)) ≤
    Real.exp (integerLogHeight M) := by
  rw [coeffHouseSum_C]
  exact house_intCast_le_exp_integerLogHeight M

end WeightBudget

theorem house_entry_le_matrixFamilyHouse2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixFamilyHouse B := by
  unfold matrixFamilyHouse
  refine le_max_of_le_right ?_
  exact le_ciSup_of_le (Set.finite_range _).bddAbove f
    (le_ciSup_of_le (Set.finite_range _).bddAbove i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Set.finite_range _).bddAbove j))

theorem one_le_matrixFamilyHouse2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : 1 ≤ matrixFamilyHouse B :=
  le_max_left _ _

variable {N q d r₁ : ℕ}

private theorem matrix_entry_bound (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    coeffHouseSum (linearForm5 (𝓞 F) B f i b : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F)) ≤ N * matrixFamilyHouse B := by
  unfold linearForm5
  refine (coeff_house_sum_sum_le _ _).trans ?_
  calc ∑ j : Fin N, coeffHouseSum (C (B f i j) * X (VariableIndex2.y b j) : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F))
      ≤ ∑ _j : Fin N, matrixFamilyHouse B * 1 := Finset.sum_le_sum fun j _ =>
        WeightBudget.coeffHouseSum_mul_le_of_le (by rw [coeffHouseSum_C]; exact house_entry_le_matrixFamilyHouse2 B f i j)
          (coeffHouseSum_X_le_one _)
    _ = N * matrixFamilyHouse B := by simp

private theorem minor_coeff_house_le_factorial (j : Fin N) :
    coeffHouseSum (signedMinor2 (𝓞 F) j : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F)) ≤ (N - 1).factorial := by
  unfold signedMinor2
  have h1 : coeffHouseSum ((-1 : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F)) ^ (j : ℕ)) ≤ 1 :=
    (WeightBudget.coeffHouseSum_pow_le_of_le (a := 1) (by rw [coeff_house_sum_neg]; exact coeff_house_sum_one_le2) _).trans
      (by rw [one_pow])
  have h2 := coeffHouseSum_det_le (Matrix.of fun b i : Fin (N - 1) =>
    (X (VariableIndex2.y b (skipIndex j i)) : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F))) (B := 1)
    (fun b i => by rw [Matrix.of_apply]; exact coeffHouseSum_X_le_one _)
  rw [one_pow, mul_one, Fintype.card_fin] at h2
  calc _ ≤ 1 * ((N - 1).factorial : ℝ) := WeightBudget.coeffHouseSum_mul_le_of_le h1 h2
    _ = _ := one_mul _

private theorem degree_X_mul_le (G : ControlIndex N q r₁ → ℕ) (g : ControlIndex N q r₁) :
    coeffHouseSum (X (VariableIndex2.A g) * complementControlMonomial (𝓞 F) G g : MvPolynomial (VariableIndex2 N q d r₁) (𝓞 F)) ≤ 1 := by
  unfold complementControlMonomial
  calc _ ≤ 1 * 1 := WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one _)
        ((coeff_house_sum_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => coeff_house_sum_nonneg2 _)
          (fun g' _ => WeightBudget.coeffHouseSum_X_pow_le_one _ _)))
    _ = 1 := one_mul 1

def matrixHeightBound (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℝ :=
  (N.factorial : ℝ) * ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) * ((controlCount N q t : ℝ) + 1) * matrixFamilyHouse B *
    Real.exp (integerLogHeight M) ^ (rankBound2 N t + maxExponent2 N q t) * Real.exp (integerLogHeight M₀)

theorem matrix_product_height_bound {t : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (hDegLe14 : shiftCoeff2 ≤ d) (j₁ j₂ : Fin N) (x : RelationIndex2 N q d (rankBound2 N t)) :
    coeffHouseSum (presentationRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) ≤ 2 *
        matrixHeightBound N q d t B M M₀ := by
  have hH : 1 ≤ matrixFamilyHouse B := one_le_matrixFamilyHouse2 B
  have hMatrixAux : 1 ≤ Real.exp (integerLogHeight M) := Real.one_le_exp (integerLogHeight_nonneg M)
  have hOneLeExpHeight : 1 ≤ Real.exp (integerLogHeight M₀) := Real.one_le_exp (integerLogHeight_nonneg M₀)
  have hOneLeFactorial : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hNLeFactorial : (N : ℝ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hTwoLeFactorial : (2 : ℝ) ≤ N.factorial := le_trans (by exact_mod_cast hN) hNLeFactorial
  have hFactorialLe2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) := one_le_pow₀ (by linarith)
  have hdPowLeSuccPow : (d : ℝ) ^ (approxDenominator N q d t) ≤ ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) :=
    (pow_le_pow_left₀ hdNonneg (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
  have hSuccLeSuccPow : (shiftCoeff2 : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) :=
    (by have : (shiftCoeff2 : ℝ) ≤ d := by exact_mod_cast hDegLe14
        linarith : (shiftCoeff2 : ℝ) + 1 ≤ d + 1).trans (le_self_pow₀ (by linarith) (by omega))
  have hKappaTwentyNonneg : (0 : ℝ) ≤ controlCount N q t := Nat.cast_nonneg _
  have hOneLeKappaTwentySucc : (1 : ℝ) ≤ (controlCount N q t : ℝ) + 1 := by linarith
  have hMr : Real.exp (integerLogHeight M) ^ (rankBound2 N t) ≤ Real.exp (integerLogHeight M) ^ (rankBound2 N t + maxExponent2 N q t) :=
    pow_le_pow_right₀ hMatrixAux (Nat.le_add_right _ _)
  have hMg : Real.exp (integerLogHeight M) ^ (maxExponent2 N q t) ≤ Real.exp (integerLogHeight M) ^ (rankBound2 N t +
      maxExponent2 N q t) :=
    pow_le_pow_right₀ hMatrixAux (Nat.le_add_left _ _)
  have hM1 : 1 ≤ Real.exp (integerLogHeight M) ^ (rankBound2 N t + maxExponent2 N q t) := one_le_pow₀ hMatrixAux
  have hP : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ → 0 ≤ a₆ →
      a₁ ≤ N.factorial → a₂ ≤ ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) → a₃ ≤ (controlCount N q t : ℝ) + 1 →
      a₄ ≤ matrixFamilyHouse B → a₅ ≤ Real.exp (integerLogHeight M) ^ (rankBound2 N t + maxExponent2 N q t) →
          a₆ ≤ Real.exp (integerLogHeight M₀) →
      a₁ * a₂ * a₃ * a₄ * a₅ * a₆ ≤ matrixHeightBound N q d t B M M₀ := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ h₁ h₂ h₃ h₄ h₅ h₆ k₁ k₂ k₃ k₄ kFive kSix
    unfold matrixHeightBound
    gcongr
  have hP1 : 1 ≤ matrixHeightBound N q d t B M M₀ := by
    simpa using hP 1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
      hOneLeFactorial hD1 hOneLeKappaTwentySucc hH hM1 hOneLeExpHeight
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · show coeffHouseSum (X (VariableIndex2.n ρ i b) - X (VariableIndex2.f670928 ρ) * linearForm5 (𝓞 F) B
      (matrixIndex ρ) i b : MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeffHouseSum_sub_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.n ρ i b :
        VariableIndex2 N q d (rankBound2 N t)))
      (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.f670928 ρ :
          VariableIndex2 N q d (rankBound2 N t)))
        (matrix_entry_bound (d := d) (r₁ := rankBound2 N t) B (matrixIndex ρ) i b))
    have := hP N 1 1 (matrixFamilyHouse B) 1 1 (Nat.cast_nonneg _) zero_le_one zero_le_one (by linarith) zero_le_one
      zero_le_one hNLeFactorial hD1 hOneLeKappaTwentySucc le_rfl hM1 hOneLeExpHeight
    exact hb.trans (by nlinarith)
  · show coeffHouseSum (X (VariableIndex2.n' ρ) - X (VariableIndex2.f670928 ρ) * X VariableIndex2.oneZero :
      MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeffHouseSum_sub_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.n' ρ :
        VariableIndex2 N q d (rankBound2 N t)))
      (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.f670928 ρ :
          VariableIndex2 N q d (rankBound2 N t)))
        (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneZero : VariableIndex2 N q d (rankBound2 N t))))
    exact hb.trans (by nlinarith)
  · fin_cases k
    · show coeffHouseSum (X VariableIndex2.energy - (∑ ρ : Fin d,
        X (VariableIndex2.f670928 ρ)) ^ approxDenominator N q d t * X VariableIndex2.oneZero :
        MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ ρ : Fin d, X (VariableIndex2.f670928 ρ) : MvPolynomial (VariableIndex2 N q d
          (rankBound2 N t)) (𝓞 F)) ≤ d :=
        (coeff_house_sum_sum_le _ _).trans ((Finset.sum_le_sum fun ρ _ => coeffHouseSum_X_le_one _).trans (by simp))
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.energy :
          VariableIndex2 N q d (rankBound2 N t)))
        (WeightBudget.coeffHouseSum_mul_le_of_le (WeightBudget.coeffHouseSum_pow_le_of_le hs (approxDenominator N q d t))
          (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneZero : VariableIndex2 N q d (rankBound2 N t))))
      have := hP 1 ((d : ℝ) ^ approxDenominator N q d t) 1 1 1 1 zero_le_one (pow_nonneg hdNonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one hOneLeFactorial hdPowLeSuccPow hOneLeKappaTwentySucc hH hM1 hOneLeExpHeight
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (X VariableIndex2.squareInterp - X VariableIndex2.energy * ∏ g : ControlIndex N q
        (rankBound2 N t), X (VariableIndex2.u g) ^ controlExponent N q t g :
        MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hp : coeffHouseSum (∏ g : ControlIndex N q (rankBound2 N t), X (VariableIndex2.u g) ^ controlExponent N q t g :
          MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ 1 :=
        (coeff_house_sum_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => coeff_house_sum_nonneg2 _)
          (fun g _ => WeightBudget.coeffHouseSum_X_pow_le_one _ _))
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le (coeffHouseSum_X_le_one (F :=
          F) (VariableIndex2.squareInterp : VariableIndex2 N q d (rankBound2 N t)))
        (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.energy :
            VariableIndex2 N q d (rankBound2 N t))) hp)
      exact hb.trans (by nlinarith)
  · show coeffHouseSum (C (M : 𝓞 F) ^ rankBound2 N t * linearForm5 (𝓞 F) B g.1 i b -
      X (VariableIndex2.u g) ^ (g.2 i : ℕ) * X (VariableIndex2.y' g i b) : MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
    have hb := WeightBudget.coeffHouseSum_sub_le_of_le
      (WeightBudget.coeffHouseSum_mul_le_of_le (WeightBudget.coeffHouseSum_pow_le_of_le
        (WeightBudget.coeffHouseSum_C_intCast_le_exp_height (σ := VariableIndex2 N q d (rankBound2 N t)) M) (rankBound2 N t))
        (matrix_entry_bound (d := d) (r₁ := rankBound2 N t) B g.1 i b))
      (WeightBudget.coeffHouseSum_mul_le_of_le
        (WeightBudget.coeffHouseSum_X_pow_le_one (F := F) (VariableIndex2.u g : VariableIndex2 N q d (rankBound2 N t)) (g.2 i : ℕ))
        (coeffHouseSum_X_le_one (F := F) (VariableIndex2.y' g i b : VariableIndex2 N q d (rankBound2 N t))))
    have := hP N 1 1 (matrixFamilyHouse B) (Real.exp (integerLogHeight M) ^ rankBound2 N t) 1 (Nat.cast_nonneg _) zero_le_one zero_le_one
      (by linarith) (pow_nonneg (Real.exp_pos _).le _) zero_le_one hNLeFactorial hD1 hOneLeKappaTwentySucc le_rfl hMr hOneLeExpHeight
    have e : Real.exp (integerLogHeight M) ^ rankBound2 N t * (N * matrixFamilyHouse B) =
        (N : ℝ) * 1 * 1 * matrixFamilyHouse B * Real.exp (integerLogHeight M) ^ rankBound2 N t * 1 := by ring
    exact hb.trans (by rw [e]; nlinarith)
  · fin_cases k
    · show coeffHouseSum ((∑ g : ControlIndex N q (rankBound2 N t), X (VariableIndex2.A g) *
        complementControlMonomial (𝓞 F) (controlExponent N q t) g) -
        C (M : 𝓞 F) ^ maxExponent2 N q t : MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hs : coeffHouseSum (∑ g : ControlIndex N q (rankBound2 N t), X (VariableIndex2.A g) *
          complementControlMonomial (𝓞 F) (controlExponent N q t) g :
          MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ controlCount N q t :=
        (coeff_house_sum_sum_le _ _).trans ((Finset.sum_le_sum fun g _ => degree_X_mul_le _ _).trans
          (by simp [controlCount, ControlIndex, Fintype.card_prod, Fintype.card_fun]))
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le hs (WeightBudget.coeffHouseSum_pow_le_of_le
        (WeightBudget.coeffHouseSum_C_intCast_le_exp_height (σ := VariableIndex2 N q d (rankBound2 N t)) M) (maxExponent2 N q t))
      have h1 := hP 1 1 (controlCount N q t) 1 1 1 zero_le_one zero_le_one hKappaTwentyNonneg zero_le_one zero_le_one zero_le_one
        hOneLeFactorial hD1 (by linarith) hH hM1 hOneLeExpHeight
      have h2 := hP 1 1 1 1 (Real.exp (integerLogHeight M) ^ maxExponent2 N q t) 1 zero_le_one zero_le_one zero_le_one zero_le_one
        (pow_nonneg (Real.exp_pos _).le _) zero_le_one hOneLeFactorial hD1 hOneLeKappaTwentySucc hH hMg hOneLeExpHeight
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * signedMinor2 (𝓞 F) j₁ - X VariableIndex2.g * X VariableIndex2.a :
        MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le
        (WeightBudget.coeffHouseSum_mul_le_of_le (WeightBudget.coeffHouseSum_C_intCast_le_exp_height (σ :=
            VariableIndex2 N q d (rankBound2 N t)) M₀)
          (minor_coeff_house_le_factorial (F := F) (q := q) (d := d) (r₁ := rankBound2 N t) j₁))
        (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.g :
            VariableIndex2 N q d (rankBound2 N t)))
          (coeffHouseSum_X_le_one (F := F) (VariableIndex2.a : VariableIndex2 N q d (rankBound2 N t))))
      have := hP ((N - 1).factorial) 1 1 1 1 (Real.exp (integerLogHeight M₀)) (Nat.cast_nonneg _) zero_le_one zero_le_one
        zero_le_one zero_le_one (Real.exp_pos _).le hFactorialLe2 hD1 hOneLeKappaTwentySucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)
    · show coeffHouseSum (C (M₀ : 𝓞 F) * (signedMinor2 (𝓞 F) j₂ + C (shiftCoeff2 : 𝓞 F) * signedMinor2 (𝓞 F) j₁) -
        X VariableIndex2.g * X VariableIndex2.oneFour : MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hx := WeightBudget.coeffHouseSum_add_le_of_le (minor_coeff_house_le_factorial (F := F) (q := q) (d := d)
          (r₁ := rankBound2 N t) j₂)
        (WeightBudget.coeffHouseSum_mul_le_of_le (p := (C (shiftCoeff2 : 𝓞 F) : MvPolynomial (VariableIndex2 N q d
            (rankBound2 N t)) (𝓞 F))) (a := (shiftCoeff2 : ℝ))
          (by rw [coeffHouseSum_C]; exact house_natCast_le2 (F := F) shiftCoeff2)
          (minor_coeff_house_le_factorial (F := F) (q := q) (d := d) (r₁ := rankBound2 N t) j₁))
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le
        (WeightBudget.coeffHouseSum_mul_le_of_le (WeightBudget.coeffHouseSum_C_intCast_le_exp_height (σ :=
            VariableIndex2 N q d (rankBound2 N t)) M₀) hx)
        (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.g :
            VariableIndex2 N q d (rankBound2 N t)))
          (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneFour : VariableIndex2 N q d (rankBound2 N t))))
      have := hP ((N - 1).factorial) ((shiftCoeff2 : ℝ) + 1) 1 1 1 (Real.exp (integerLogHeight M₀)) (Nat.cast_nonneg _)
        (by positivity) zero_le_one zero_le_one zero_le_one (Real.exp_pos _).le hFactorialLe2 hSuccLeSuccPow
            hOneLeKappaTwentySucc hH hM1 le_rfl
      have e : Real.exp (integerLogHeight M₀) * (((N - 1).factorial : ℝ) + (shiftCoeff2 : ℝ) * (N - 1).factorial) =
          ((N - 1).factorial : ℝ) * ((shiftCoeff2 : ℝ) + 1) * 1 * 1 * 1 * Real.exp (integerLogHeight M₀) := by ring
      exact hb.trans (by rw [e]; nlinarith)
    · show coeffHouseSum (X VariableIndex2.oneSix * X VariableIndex2.a + X VariableIndex2.oneSeven *
        X VariableIndex2.oneFour - C (M₀ : 𝓞 F) : MvPolynomial (VariableIndex2 N q d (rankBound2 N t)) (𝓞 F)) ≤ _
      have hb := WeightBudget.coeffHouseSum_sub_le_of_le (WeightBudget.coeffHouseSum_add_le_of_le
          (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneSix :
              VariableIndex2 N q d (rankBound2 N t)))
            (coeffHouseSum_X_le_one (F := F) (VariableIndex2.a : VariableIndex2 N q d (rankBound2 N t))))
          (WeightBudget.coeffHouseSum_mul_le_of_le (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneSeven :
              VariableIndex2 N q d (rankBound2 N t)))
            (coeffHouseSum_X_le_one (F := F) (VariableIndex2.oneFour : VariableIndex2 N q d (rankBound2 N t)))))
        (WeightBudget.coeffHouseSum_C_intCast_le_exp_height (σ := VariableIndex2 N q d (rankBound2 N t)) M₀)
      have := hP 2 1 1 1 1 (Real.exp (integerLogHeight M₀)) zero_le_two zero_le_one zero_le_one zero_le_one zero_le_one
        (Real.exp_pos _).le hTwoLeFactorial hD1 hOneLeKappaTwentySucc hH hM1 le_rfl
      exact hb.trans (by nlinarith)

theorem matrix_expression_exp_bound {t : ℕ} (hN : 1 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) :
    2 * matrixHeightBound N q d t B M M₀ ≤ Real.exp (1 + (N : ℝ) * N + ((approxDenominator N q d t + 1 : ℕ) : ℝ) * d +
      (((logSizeBound3 N q : ℕ) : ℝ) * 1 + (N : ℝ) * rankBound2 N t) + Real.log (matrixFamilyHouse B) +
      ((rankBound2 N t + maxExponent2 N q t : ℕ) : ℝ) * integerLogHeight M + integerLogHeight M₀) := by
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hFactorialLeExpSq : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
    calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
      _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm
  have hD : ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) ≤ Real.exp (((approxDenominator N q d t + 1 : ℕ) : ℝ) * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (d : ℝ)]) _
  have hq : q + 1 < 2 ^ logSizeBound3 N q := by
    have hqSuccLeProduct : q + 1 ≤ 8 * (q + 1) * N := by nlinarith
    exact lt_of_le_of_lt hqSuccLeProduct (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hT : (controlCount N q t : ℝ) + 1 ≤ Real.exp (((logSizeBound3 N q : ℕ) : ℝ) * 1 + (N : ℝ) * rankBound2 N t) := by
    have hr : ((rankBound2 N t : ℝ) + 1) ^ N ≤ Real.exp ((N : ℝ) * rankBound2 N t) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (rankBound2 N t : ℝ)]) _
    have hr1 : (1 : ℝ) ≤ ((rankBound2 N t : ℝ) + 1) ^ N :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (rankBound2 N t) : (0 : ℝ) ≤ _)])
    have hq' : (q : ℝ) + 1 ≤ Real.exp (((logSizeBound3 N q : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]
      calc (q : ℝ) + 1 ≤ (2 : ℝ) ^ logSizeBound3 N q := by exact_mod_cast hq.le
        _ ≤ Real.exp 1 ^ logSizeBound3 N q := pow_le_pow_left₀ (by norm_num) e2 _
    have hn : (controlCount N q t : ℝ) = q * ((rankBound2 N t : ℝ) + 1) ^ N := by unfold controlCount; push_cast; ring
    rw [hn, Real.exp_add]
    have hqPos2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc (q : ℝ) * ((rankBound2 N t : ℝ) + 1) ^ N + 1 ≤ ((q : ℝ) + 1) * ((rankBound2 N t : ℝ) + 1) ^ N := by nlinarith
      _ ≤ _ := mul_le_mul hq' hr (by positivity) (Real.exp_pos _).le
  have hH : matrixFamilyHouse B ≤ Real.exp (Real.log (matrixFamilyHouse B)) :=
    (Real.exp_log (lt_of_lt_of_le one_pos (one_le_matrixFamilyHouse2 B))).ge
  have hBValueNonneg : 0 ≤ matrixFamilyHouse B := le_trans zero_le_one (one_le_matrixFamilyHouse2 B)
  have hMk : Real.exp (integerLogHeight M) ^ (rankBound2 N t + maxExponent2 N q t) =
      Real.exp (((rankBound2 N t + maxExponent2 N q t : ℕ) : ℝ) * integerLogHeight M) := (Real.exp_nat_mul _ _).symm
  unfold matrixHeightBound
  rw [hMk]
  calc 2 * ((N.factorial : ℝ) * ((d : ℝ) + 1) ^ (approxDenominator N q d t + 1) * ((controlCount N q t : ℝ) + 1) * matrixFamilyHouse B *
        Real.exp (((rankBound2 N t + maxExponent2 N q t : ℕ) : ℝ) * integerLogHeight M) * Real.exp (integerLogHeight M₀))
      ≤ Real.exp 1 * (Real.exp ((N : ℝ) * N) * Real.exp (((approxDenominator N q d t + 1 : ℕ) : ℝ) * d) *
        Real.exp (((logSizeBound3 N q : ℕ) : ℝ) * 1 + (N : ℝ) * rankBound2 N t) * Real.exp (Real.log (matrixFamilyHouse B)) *
        Real.exp (((rankBound2 N t + maxExponent2 N q t : ℕ) : ℝ) * integerLogHeight M) * Real.exp (integerLogHeight M₀)) := by
        gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

def masterConst (N q d t u : ℕ) : ℕ :=
  N + q + d + t + u + wittLength N q t + rankBound2 N t + heightParam2 N q d t + relationDegree N q d t +
      approxDenominator N q d t + maxExponent2 N q t +
    degreeProduct N q d t + importedOrder N q d t + degreeIncrement N q d t u + degreeSeq N q d t u (d + 1) +
        slotDegreeBound N q d t u (d + 1) +
    heightCap N q d t + controlCount N q t + 10

theorem kappaBound_eq_pow (N q d t u : ℕ) : totalSize N q d t u = masterConst N q d t u ^ 8 := rfl

theorem parameters_le_common_bound (N q d t u : ℕ) :
    N ≤ masterConst N q d t u ∧ q ≤ masterConst N q d t u ∧ d ≤ masterConst N q d t u ∧ heightParam2 N q d t ≤ masterConst N q d t u ∧
      approxDenominator N q d t ≤ masterConst N q d t u ∧ heightCap N q d t ≤ masterConst N q d t u ∧ 10 ≤ masterConst N q d t u := by
  unfold masterConst
  omega

theorem twenty_mul_pow_le_kappa (N q d t u : ℕ) : 20 * masterConst N q d t u ^ 4 ≤ totalSize N q d t u := by
  rw [kappaBound_eq_pow]
  have h := (parameters_le_common_bound N q d t u).2.2.2.2.2.2
  have h4 : 10 ^ 4 ≤ masterConst N q d t u ^ 4 := Nat.pow_le_pow_left h 4
  calc 20 * masterConst N q d t u ^ 4 ≤ masterConst N q d t u ^ 4 * masterConst N q d t u ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
    _ = masterConst N q d t u ^ 8 := by ring

end Field
end ArithmeticCore.Roth2.Subspace2
