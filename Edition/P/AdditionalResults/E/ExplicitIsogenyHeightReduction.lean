/- Reading edition
Uses existence of Legendre models and a logarithmic estimate to convert an implicit degree
bound and a parameter height comparison into an explicit isogeny height bound.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial IntermediateField

noncomputable section

namespace HeightReduction

theorem log_six_mul_le_power : LogSixMulPowerBound := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem affineHeight_nonneg {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight2 x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem exists_legendre_variable_change {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (ApproximableFamily : WeierstrassCurve.VariableChange F), ApproximableFamily • E = legendreCurveAt l := by
  have hCubicFactor : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [hCubicFactor]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have hQuadFactor : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, hRoot⟩ := IsAlgClosed.exists_root _ (by rw [hQuadFactor]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hRoot
  obtain ⟨e3, hE3Def⟩ : ∃ e3 : F, e3 = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have hA2Eq : E.a₂ = -(e1 + e2 + e3) - E.a₁ ^ 2 / 4 := by rw [hE3Def]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * e3 + e2 * e3) - E.a₁ * E.a₃ / 2 := by
    rw [hE3Def]; linear_combination hRoot
  have hA6Eq : E.a₆ = -(e1 * e2 * e3) - E.a₃ ^ 2 / 4 := by
    rw [hE3Def]; linear_combination he1 - e1 * hRoot
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - e3) * (e2 - e3)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hA2Eq, ha4, hA6Eq]
    ring
  have hDiscrNe : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply hDiscrNe
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have he2Eq : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst he2Eq
  refine ⟨(e3 - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, legendreCurveAt]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, legendreCurveAt, legendreA2Coeff, Units.val_inv_eq_inv_val,
      Units.val_mk0, hA2Eq]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, legendreCurveAt]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, legendreCurveAt, Units.val_inv_eq_inv_val,
      Units.val_mk0, hA2Eq, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, legendreCurveAt, Units.val_inv_eq_inv_val,
      Units.val_mk0, hA2Eq, ha4, hA6Eq]
    field_simp
    ring

theorem add_le_mul_of_le (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ isogenyHeightScale d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with hXDef14
  have hdLeX : (d : ℝ) ≤ X := by rw [hXDef14]; nlinarith
  have hX : 1 ≤ X := le_trans hd' hdLeX
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hNPos
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have hPowerEqN : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hLogLe : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have hOneLeXu : 1 ≤ X * u := by nlinarith
  have hALe : A ≤ 1011960000 * (X * u) := by
    have hLogSumLe : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have hALeLinear : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left hLogSumLe (by positivity)
    have hduLeXu : (d : ℝ) * u ≤ X * u := by nlinarith
    have hXLeXu : X ≤ X * u := by nlinarith
    have hExpandEq : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [hXDef14]; ring
    linarith
  have hell : ((isogenyHeightScale d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((isogenyHeightScale d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold isogenyHeightScale
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le hALe (by positivity)
    nlinarith
  have hNLePow : (N : ℝ) ≤ ((isogenyHeightScale d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [hPowerEqN]; exact le_trans hNLePow (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := hPowerEqN.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem exists_legendre_parameter {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, HasLegendreParameter W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, ApproximableFamily, h⟩ := exists_legendre_variable_change (W.baseChange (AlgebraicClosure K))
  exact ⟨l, ApproximableFamily, h⟩

end HeightReduction

theorem log_six_mul_power_bound : LogSixMulPowerBound := HeightReduction.log_six_mul_le_power

theorem period_method_main : ForwardStep := by
  intro hIE hField _ K _ _ W _ N hN2 hT
  obtain ⟨l, hLegendre⟩ := HeightReduction.exists_legendre_parameter W
  exact HeightReduction.add_le_mul_of_le _ _ _ _ Module.finrank_pos (HeightReduction.affineHeight_nonneg _)
    (hField K W l hLegendre) (hIE K W N l hLegendre hN2 hT)

end

end CyclicIsogenyBounds.PeriodMethod
