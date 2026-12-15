/- Reading edition
Iterates elimination of successive Taylor degrees to construct a bounded integer
polynomial matching a given Taylor expansion below degree m.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

private theorem house_sub_le3 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem one_and_arity_le_scale {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : BoundedIntegralPresentationWithFrame s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logApproximationScale F := by
    unfold logApproximationScale idealApproximationConstant
    have he := Real.one_le_exp hdisc
    have hOneLeSq : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have hFourLeLog : 4 ≤ Real.log (integralBasisConstant F) := by
    unfold integralBasisConstant
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem subst_taylor_sub {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : taylorExpansion s (P - Q) = taylorExpansion s P - taylorExpansion s Q := by
  simp only [taylorExpansion, map_sub]

private theorem taylor_add {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : taylorExpansion s (P + Q) = taylorExpansion s P + taylorExpansion s Q := by
  simp only [taylorExpansion, map_add]

private theorem weighted_coeff_bound_mono {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : hasWeightedJetBound ℓ m η B) :
    hasWeightedJetBound ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem weighted_coeff_bound_sub {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : hasWeightedJetBound ℓ m η B) (h' : hasWeightedJetBound ℓ m η' B') :
    hasWeightedJetBound ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact house_sub_le3 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem bounded_int_polynomial_zero {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    hasWeightedPolynomialBound ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem bounded_int_polynomial_add {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : hasWeightedPolynomialBound ℓ k P B) (h' : hasWeightedPolynomialBound ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : hasWeightedPolynomialBound ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB

private theorem exp_step_le_exp_quadratic_mul {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have hSuccLeM : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have hXNonneg : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have hXAddLambdaLe : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have hLambdaNonneg : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hCNonneg : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp hXNonneg
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem iterated_taylor_elimination (hN : weightedPolynomialEstimates) (hS : leadingJetLiftStatement) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : BoundedIntegralPresentationWithFrame s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      congrBelowDegree a (taylorExpansion s Q) 0 → hasWeightedJetBound ℓ m (taylorExpansion s Q) C →
      ∃ R, congrBelowDegree m (taylorExpansion s R) (taylorExpansion s Q) ∧
        hasWeightedPolynomialBound ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := one_and_arity_le_scale hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, bounded_int_polynomial_zero _ (by simp)⟩
    rw [hQ μ hμ]
    simp [taylorExpansion]
  | succ n ih =>
    intro a ha Q C hC hQ hQCondition
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', hApproxBound, hApproxSpec⟩ := hS F r a s ℓ Λ C hs hC Q hQ (weighted_coeff_bound_mono ham le_rfl hQCondition)
    have hNormEstimate := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.house_le_of_places).1 P' hApproxSpec
    have hQ' : hasWeightedJetBound ℓ m (taylorExpansion s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [subst_taylor_sub]
      exact weighted_coeff_bound_mono le_rfl (exp_step_le_exp_quadratic_mul ham hr hΛ hC) (weighted_coeff_bound_sub hQCondition hNormEstimate)
    have hTaylorDiffVanish : congrBelowDegree (a + 1) (taylorExpansion s (Q - P')) 0 := by
      intro μ hμ
      rw [subst_taylor_sub, coeff_sub, hApproxBound μ hμ, sub_self]
      simp
    obtain ⟨R, hCoeffZero26, hRemainderBound2⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) hTaylorDiffVanish hQ'
    refine ⟨R + P', fun μ hμ => ?_, bounded_int_polynomial_add hRemainderBound2 hApproxSpec le_rfl (by omega) ?_⟩
    · have hc : (taylorExpansion s R + taylorExpansion s P').coeff μ
          = (taylorExpansion s R).coeff μ + (taylorExpansion s P').coeff μ := by simp
      rw [taylor_add, hc, hCoeffZero26 μ hμ, subst_taylor_sub, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have hSuccLeM : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have hExpLePowSucc : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have hCNonneg : 0 ≤ C := by linarith
      have hScaledExpLe := mul_le_mul_of_nonneg_right (hE.trans hExpLePowSucc) hCNonneg
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring

private theorem exp_sum_le_exp_cubic {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hLambdaNonneg : 0 ≤ Λ := by linarith
  have hExpPowEq : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hMLeExp : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [hExpPowEq, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr

theorem taylor_lift_of_elimination_steps : exactJetLiftReduction := by
  intro hN hS hAuxEstimate F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := one_and_arity_le_scale hs
  obtain ⟨P₀, hInitialPolyBound, hInitialPolySpec⟩ := hAuxEstimate F r m s ℓ Λ B hs hB (taylorExpansion s P) hP
  have hQ : hasWeightedJetBound ℓ m (taylorExpansion s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [subst_taylor_sub]; exact hInitialPolyBound
  have hOneLeExp : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, hCoeffZero26, hRemainderBound2⟩ := iterated_taylor_elimination hN hS hs m 0 (zero_add m) (P - P₀) _ hOneLeExp
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, bounded_int_polynomial_add hInitialPolySpec hRemainderBound2 (by omega) le_rfl ?_⟩
  · have hc : (taylorExpansion s P₀ + taylorExpansion s R).coeff μ
        = (taylorExpansion s P₀).coeff μ + (taylorExpansion s R).coeff μ := by simp
    rw [taylor_add, hc, hCoeffZero26 μ hμ, subst_taylor_sub, coeff_sub, add_sub_cancel]
  · linarith [exp_sum_le_exp_cubic (m := m) hΛ]

theorem bounded_taylor_lift_assembly : exactJetLiftReduction := taylor_lift_of_elimination_steps

end ArithmeticCore.NumberFields
