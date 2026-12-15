/- Reading edition
Derives logarithmic house bounds for integral coordinates and linear combination
coefficients, the defining relation, the embedded curve polynomial, and a bounded
auxiliary value.
-/

import P.NumberFields.S.SmallIntegralLinearCombination
import P.Arithmetic.E.ExplicitCubicLiftBound

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Polynomial ArithmeticCore.D HeightElimination ArithmeticCore.D.IntegralRootLifting

variable {F : Type} [Field F] [NumberField F]

theorem first_multiplier_le_of_relation {μ h X Z M U₂ U₁ : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h) (hPointNondeg : μ * Real.exp h ≤ 2 * X)
    (hNondeg2 : X ≤ 3 * μ * Real.exp h) (hDataZ : Z ≤ 2 * X) (hM : M ≤ 9 * μ ^ 2) (hU₂ : U₂ ≤ μ * X) (hLogSumAddOneNonneg : 0 ≤ Z)
    (hU₁ : U₁ * X ≤ M + U₂ * Z) : U₁ ≤ (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h := by
  have hEstimate45 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hX : 0 < X := by nlinarith [Real.exp_pos h]
  have a1 : 9 * μ ^ 2 ≤ 18 * μ * X := by nlinarith
  have a2 : U₂ * Z ≤ μ * X * (2 * X) := mul_le_mul hU₂ hDataZ hLogSumAddOneNonneg (by nlinarith)
  have h2 : U₁ * X ≤ (18 * μ + 2 * μ * X) * X := by nlinarith
  have h3 := le_of_mul_le_mul_right h2 hX
  have b1 : 2 * μ * X ≤ 2 * μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left hNondeg2 (by linarith)
  have b2 : 18 * μ ≤ 18 * μ ^ 2 * Real.exp h := by nlinarith
  nlinarith

theorem log_house_bounds_of_place_estimates (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) {μ h E : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h)
    (hE : 1 ≤ E) (h3μ : 3 * μ ≤ Real.exp (2 * E)) (x z m₀ u₁ secondVolume : 𝓞 F) (hz : (z : F) = t * x)
    (hxw : ∀ w : InfinitePlace F, μ * Real.exp h ≤ 2 * w (x : F) ∧ w (x : F) ≤ 3 * μ * Real.exp h)
    (hMuLe7 : ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * μ ^ 2 ∧ w (secondVolume : F) ≤ μ * w (x : F))
    (hrel : m₀ = u₁ * x + secondVolume * z) :
    logHouse x ≤ h + 2 * E ∧ logHouse z ≤ h + 2 * E + 1 ∧ logHouse m₀ ≤ 4 * E ∧ logHouse u₁ ≤ h + 4 * E + 2 ∧ logHouse secondVolume ≤ h + 4 * E := by
  have hExpPos := Real.exp_pos h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hETPow := six_le_exp_two
  have hEAux2 : (3 * μ) * (3 * μ) ≤ Real.exp (4 * E) := by
    have := mul_le_mul h3μ h3μ (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show 2 * E + 2 * E = 4 * E by ring] at this
  have hzt : ∀ w : InfinitePlace F, w (z : F) ≤ 2 * w (x : F) := by
    intro w
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right (ht w) (apply_nonneg w _)
  have hxW : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * E) := by
    intro w
    rw [Real.exp_add]
    have h1 := (hxw w).2
    have h2 := mul_le_mul_of_nonneg_right h3μ hExpPos.le
    linarith
  refine ⟨ArithmeticCore.F.logHouse_le_of_places_le x _ (by linarith) hxW, ArithmeticCore.F.logHouse_le_of_places_le z _ (by linarith) fun w => ?_,
    ArithmeticCore.F.logHouse_le_of_places_le m₀ _ (by linarith) fun w => ?_, ArithmeticCore.F.logHouse_le_of_places_le u₁ _ (by linarith) fun w => ?_,
    ArithmeticCore.F.logHouse_le_of_places_le secondVolume _ (by linarith) fun w => ?_⟩
  · rw [Real.exp_add (h + 2 * E)]
    have h1 := hzt w
    have h2 := hxW w
    have h3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (h + 2 * E)).le
    linarith
  · have := (hMuLe7 w).1
    nlinarith
  · have e : (u₁ : F) * x = m₀ - secondVolume * z := by rw [hrel]; push_cast; ring
    have h1 : w (u₁ : F) * w (x : F) ≤ w (m₀ :      F) + w (secondVolume : F) * w (z : F) := by
      rw [← map_mul, e]
      refine (AbsoluteValue.sub_le_add _ _ _).trans ?_
      rw [map_mul]
      exact le_rfl
    have h4 := first_multiplier_le_of_relation hμ hh (hxw                   w).1 (hxw w).2 (hzt w) (hMuLe7 w).1 (hMuLe7 w).2 (apply_nonneg w _) h1
    have h5 : (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h ≤ Real.exp 2 * Real.exp (4 * E) * Real.exp h := by
      have := mul_le_mul (by linarith : (8 / 3      : ℝ) ≤ Real.exp 2) hEAux2 (by positivity) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right this hExpPos.le
    have e2 : Real.exp (h + 4 * E + 2) = Real.exp   2 * Real.exp (4 * E) * Real.exp h := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e2]
    linarith
  · rw [Real.exp_add]
    have h1 := (hMuLe7 w).2
    have h2 := (hxw w).2
    have h3 : μ * w (x : F) ≤ μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right hEAux2 hExpPos.le
    nlinarith

theorem log_house_linear_relation_coeff_le (m₀ : 𝓞 F) (m : Fin 5 →₀ ℕ) :
    logHouse ((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) (𝓞 F)).coeff m) ≤ logHouse m₀ + 2 := by
  have hHouseOne3 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have hCoeffHouse : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
      𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · rw [MvPolynomial.coeff_X]
      split_ifs
      · simpa using hHouseOne3.le
      · simp [NumberField.house]
    · simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
      house ((m₀ : 𝓞 F) : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · simp [NumberField.house]
  have hDecomp3 := house_le_exp_log_house m₀
  have hLowerBound : 0 ≤ logHouse m₀ := Real.log_nonneg (le_max_left _ _)
  have hETPow := six_le_exp_two
  have e0 : 1 ≤ Real.exp (logHouse m₀) := Real.one_le_exp hLowerBound
  have hEstimate12 : 6 * Real.exp (logHouse m₀) ≤ Real.exp 2 * Real.exp (logHouse m₀) :=
    mul_le_mul_of_nonneg_right hETPow (Real.exp_pos _).le
  have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
      MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤ Real.exp (logHouse m₀ + 2) := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    push_cast
    calc _ ≤ house _ + house _ + house _ := by
          refine (house_sub_le _ _).trans ?_
          gcongr
          exact house_sub_le _ _
      _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, hCoeffHouse 3 0, hCoeffHouse 4 2]
      _ ≤ Real.exp 2 * Real.exp (logHouse m₀) := by linarith
      _ = Real.exp (logHouse m₀ + 2) := by rw [← Real.exp_add, add_comm]
  exact log_house_le_of_house_le_exp3 _ (by linarith) hb

theorem log_house_embed_curve_coeff_le {a N : ℕ} {Λ : ℝ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N G) (hΛ : 0 ≤ Λ)
    (hs : ∀ i m, logHouse ((G.coeff i).coeff m) ≤ Λ) (m : Fin 5 →₀ ℕ) : logHouse ((embedCurvePolynomial G).coeff m) ≤ N + Λ := by
  have hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (house_le_exp_log_house _).trans (Real.exp_le_exp.2 (hs i m))
  have hb := house_coeff_embedding_le hG (Real.exp_pos Λ).le hc m
  have hb' : house (((embedCurvePolynomial G).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
    refine hb.trans ?_
    rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (N : ℝ)]
  exact log_house_le_of_house_le_exp3 _ (by positivity) hb'

theorem log_house_le_of_exp_product_bound {a N : ℕ} {Λ B : ℝ} (y : 𝓞 F) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hy : house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * Real.exp B ^ a)) :
    logHouse y ≤ N + a * N + Λ + a * B := by
  have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * B) := by
    refine hy.trans ?_
    have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
    have e3 : Real.exp B ^ a = Real.exp (a * B) := (Real.exp_nat_mul _ _).symm
    rw [e3]
    calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * B))
        ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * B)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  exact log_house_le_of_house_le_exp3 _ (by positivity) hb

end ArithmeticCore.NumberFields
