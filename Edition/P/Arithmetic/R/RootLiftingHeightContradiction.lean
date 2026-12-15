/- Reading edition
Combines reduction estimates, auxiliary polynomials, and Witt vanishing to exclude large
integral root lifts and bound the height of a curve parameter.
-/

import P.Arithmetic.U.UniformWittVanishingStatement
import P.NumberFields.U.UniformCurveHeightByLiftContradiction

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination
open NumberFields

theorem false_of_large_integral_root_lift {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : nondegenerateReductionBound cd) (hS : liftNonvanishingReductionBound cp)
    (hA : AuxPolynomialModPStatement) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * sourceFieldTerm F ≤ J → nonzeroWittVanishing F (Fin 5) (Fin 2) 2 1 (hCompat8 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : BoundedIntegralCurveData a N Λ G α β lam) (hΛ : Λ ≤ L) (hLBound2 : 1 ≤ L)
    (hPAux : IntegralRootLifting a N L G h m₀ z)
    (hh : 4 * ((hCompat8 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (hPhiAux2 : B * sourceFieldTerm F ≤ 2 * h) : False := by
  have hnNonneg := curve_bound_succ_le a N
  have hSizeLower9 : 16 * a ≤ hCompat8 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold hCompat8
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ hCompat8 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold hCompat8
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨hIndexJ, hLSuccEq, hB2, hca, hγ, hLeJ⟩ := parameter_inequalities_of_large_height (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha hSizeLower9 hnNonneg hwk hB0 hD0 hLBound2 hh
  obtain ⟨J, hJAux2⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← hJAux2] at hIndexJ hB2 hLeJ hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) hIndexJ.le
  have hCoeffBound3 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ hIndexJ.ne'
  have hBaseLeJ : B * sourceFieldTerm F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hhNonneg2 : 0 ≤ h := by linarith
    rw [hJAux2]
    nlinarith
  obtain ⟨E₁, hWithin, hEOneAux, hEOneSpec⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, hESecond, hETwoAux, hETwoSpec2⟩ := hS a N F G L h m₀ z (hID.toBoundedIntegralForm.mono hΛ) hPAux
  have hCApplied := hC J hBaseLeJ
  have hz : ∀ l, logHouse (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc logHouse (z l) ≤ wt a l * (h + L) := hPAux.size l
        _ = c * wt a l * J := by rw [← hCoeffBound3]; ring
    · have := mul_le_mul_of_nonneg_left (weaken_factorial_parameter ha l) hc0
      linarith
  have hρ : ∀ i, hasDegreeAndHeightBound (hCompat8 a N) B J (rho2 G m₀ i) ∧ MvPolynomial.eval z (rho2 G m₀ i) = 0 :=
    fun i => ⟨⟨(hPAux.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((hPAux.rel i).2.1 m) hB0) hB2⟩,
      (hPAux.rel i).2.2⟩
  have hKey2 : ∀ j < 1, (fun _ => degreeBound17 a N + 1) j ≤ hCompat8 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * degreeBound17 a N) j ∧ (fun _ => c * degreeBound17 a N) j + 1 / (hCompat8 a N : ℝ) ≤
        ((fun _ => degreeBound17 a N + 1) j : ℕ) * (logNorm2 (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨hnNonneg, hPAux.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact hPAux.norm
  have hMk : logNorm2 (E₁ * E₂) ≤ hCompat8 a N * J := by
    have h1 := log_norm_le_log_house (E₁ * E₂)
    have h2 := ArithmeticCore.F.LogHouse.logHouse_mul_le2 E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at hLeJ hETwoAux
    linarith
  obtain ⟨p, hp, σ, hu, hkp, hVanish2⟩ := hCApplied z (rho2 G m₀) (fun _ => 0) (fun _ => degreeBound17 a N + 1)
    (fun l => c * wt a l) (fun _ => c * degreeBound17 a N) (E₁ * E₂) hz hρ hKey2 (mul_ne_zero hWithin hESecond) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have hDAux4 := hEOneSpec p σ hu.1 hkp
  obtain ⟨hFBound, hPair2, hxz, hx0, hm0⟩ := hETwoSpec2 p σ hu.2
  obtain ⟨Q, hQLower, hPowNonnegQ, hMemQ, hNeZeroQ⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ hFBound hDAux4 hPair2 hxz hx0 hm0 fun q => eval_rho_map_eq_zero σ m₀ z q (hPAux.rel q).2.2
  apply hNeZeroQ
  apply hVanish2 Q
  simp only [map_eval_coeff] at hMemQ
  exact mem_witt_null_space_one hQLower (mem_weight_at_most_scale hc0 hPowNonnegQ) hMemQ

theorem parameter_height_le_of_reductions {cm countable_algebraicClosure_rat cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : integralModelReduction cm) (hQ : BoundedIntegralRootLifting countable_algebraicClosure_rat)
    (hD : nondegenerateReductionBound cd) (hS : liftNonvanishingReductionBound cp) (hA : AuxPolynomialModPStatement) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * sourceFieldTerm F ≤ J → nonzeroWittVanishing F (Fin 5) (Fin 2) 2 1 (hCompat8 a N) B J) {G : (BinaryPolynomial F)[X]} {α β : F}
    {lam : BinaryPolynomial F} (hData6 : WeightedCurveData a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    StatementData.ht t ≤ auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N * (inputHeight G α β lam + sourceFieldTerm F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have hKFive := five_le_curve_bound a N
  have hBC : B + 1 ≤ auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N := by
    unfold NumberFields.auxiliary_arithmetic_input
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (one_le_field_constant2 (F := F))
  have hDerivAux := curve_data_height_nonneg G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = inputHeight G α β lam + fieldConstant2 F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((countable_algebraicClosure_rat a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (hCompat8 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have hExpFactor : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have hcAux : (0 : ℝ) ≤ countable_algebraicClosure_rat a N := Nat.cast_nonneg _
  have hLBound2 : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((countable_algebraicClosure_rat a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ hCompat8 a N := by exact_mod_cast hKFive
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ hCompat8 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have hLBound9 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have hScaledXLeL : (countable_algebraicClosure_rat a N : ℝ) * ((cm a N : ℝ) * X + fieldConstant2 F) ≤ L := by
    rw [hL]
    have : fieldConstant2 F ≤ X := by linarith
    nlinarith
  have hCX : (auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold NumberFields.auxiliary_arithmetic_input
    push_cast
    ring
  have hFieldTermLe : (auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N : ℝ) * fieldConstant2 F ≤ auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N * sourceFieldTerm F :=
    mul_le_mul_of_nonneg_left (field_constant_le_source_constant F) (Nat.cast_nonneg _)
  have hCNonneg : (0 : ℝ) ≤ auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have hDerivTermNonneg : (0 : ℝ) ≤ auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N * inputHeight G α β lam := mul_nonneg hCNonneg hDerivAux
  have hPowLe : 8 * P * L < StatementData.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have hFieldTermLtHeight : auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp (fun _ => B) a N * sourceFieldTerm F < StatementData.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) hData6 (by rw [hX]) s t hst with
    aeval_smul_of_isHomogeneous25 | ⟨G', α', β', bivariatePoly3, s', t', hID, hres, hst', hHeightEq7, hinf⟩
  · linarith
  obtain ⟨m₀, z, hPAux⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) hData6.a1 hData6.N2 hID.toBoundedIntegralForm hres hst' hinf
  have hMonoBC := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (field_constant_le_source_constant F)))
  exact false_of_large_integral_root_lift hD hS hA hC hData6.a1 hData6.N2 hID hLBound9 hLBound2 (hPAux.mono hScaledXLeL)
    (by rw [← hP]; linarith) (by linarith)

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
