/- Reading edition
Combines a quartic discriminant estimate for reduced residue representatives with an
explicit power comparison to obtain the unit adjustment bound at the next growth level.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.E.ExplicitUnitAdjustment
import P.ExplicitBounds.S.SpecializationAndIntegralHeightBounds
import P.ExplicitBounds.I.IntegralCoordinatesAndSmallResidues

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem exists_small_residue_representative (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHouse y ≤ ArithmeticCore.integerLogHeight m + (2 * (d : ℝ) * (IntegralCoordinateTransfer.coordinateHeightFactor d :
          ℝ) + d) * onePlusLogAbsDiscriminant
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := PeriodBounds.QuotientAndDeterminantSizeBounds.exists_integral_coordinate_data2 F d hd
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := PeriodBounds.QuotientAndDeterminantSizeBounds.one_le_log_discr_bound
  have hK : logHouse θ ≤ (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) * onePlusLogAbsDiscriminant F := hT.hLogHouseLe3
  have hΔ : ArithmeticCore.integerLogHeight Δ ≤ (IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F := hT.deltaHeight
  have hMulNe : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.mul_eq_sum_proj_mul x, e2, hy]
    ring
  have hDeltaNe : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := NumberFieldReduction2.logHouse_le_of_mul y _ hDeltaNe
  rw [hd, NumberFieldReduction2.logHouse_intCast] at h1
  have hTermBound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHouse ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ ArithmeticCore.integerLogHeight Δ +
          ArithmeticCore.integerLogHeight m + d * logHouse θ := by
    intro a _
    have r1 := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_int_smul_le (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : ArithmeticCore.integerLogHeight (co x a % (Δ * m)) ≤ ArithmeticCore.integerLogHeight (Δ * m) := by
      apply PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_mono_of_abs_le
      have hn := Int.emod_nonneg (co x a) hMulNe
      have hl := Int.emod_lt (co x a) hMulNe
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have hHeightMul := PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_mul_le3 Δ m
    have hHeightPow := NumberFieldReduction2.logHouse_pow_le θ a
    have hAMulLe : (a : ℝ) * logHouse θ ≤ d * logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 θ)
    linarith
  have hB : 0 ≤ ArithmeticCore.integerLogHeight Δ + ArithmeticCore.integerLogHeight m + d * logHouse θ := by
    have := PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg Δ; have :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_nonneg4 θ)
    linarith
  have h2 := PeriodBounds.QuotientAndDeterminantSizeBounds.log_house_sum_le_add_card Finset.univ _ hB hTermBound
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hDeltaLe : ((d : ℝ) - 1) * ArithmeticCore.integerLogHeight Δ ≤ d * ArithmeticCore.integerLogHeight
      Δ := by nlinarith [PeriodBounds.QuotientAndDeterminantSizeBounds.integer_log_height_nonneg Δ]
  have hDeltaBound : (d : ℝ) * ArithmeticCore.integerLogHeight Δ ≤ d * ((IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hThetaBound : (d : ℝ) * logHouse θ ≤ d * ((IntegralCoordinateTransfer.coordinateHeightFactor d :
      ℝ) * onePlusLogAbsDiscriminant F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hdLe : (d : ℝ) ≤ d * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem coordinate_height_factor_quartic_le (d : ℕ) :
    2 * (d : ℝ) * (IntegralCoordinateTransfer.coordinateHeightFactor d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 :=
        by
  simp only [IntegralCoordinateTransfer.coordinateHeightFactor]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem exists_quartic_reduced_representative (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHouse y ≤ ArithmeticCore.integerLogHeight m + 81 * ((d : ℝ) + 1) ^ 4 *
        onePlusLogAbsDiscriminant F := by
  obtain ⟨y, hy, hle⟩ := exists_small_residue_representative d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ onePlusLogAbsDiscriminant F := zero_le_one.trans
      (PeriodBounds.QuotientAndDeterminantSizeBounds.one_le_log_discr_bound (F := F))
  gcongr
  exact coordinate_height_factor_quartic_le d

private theorem scaled_quartic_pow_five_le_pow (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring

private theorem pow_le_forwardStep {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, hSecond⟩, hRest⟩ := h
  have hIdLe : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := hSecond x
  have h62Le : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h62Le
    _ ≤ G b := hSecond b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hIdLe 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hRest b

theorem ForwardStepInputs.unit_adjustment_bound : holdsAfterForwardStep EffectiveChain.unitAdjustmentBound := by
  intro a G G' hGProp ζ φ _ _ d A g C hg hLast
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (scaled_quartic_pow_five_le_pow g).trans (pow_le_forwardStep hGProp g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have hgNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgLe : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg hgNonneg 2, pow_nonneg hgNonneg 3, pow_nonneg hgNonneg 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans hgLe
  refine EffectiveChain.unit_adjustment_explicit PeriodBounds.QuotientAndDeterminantSizeBounds.exists_ideal_element_approx_logs
    PeriodBounds.QuotientAndDeterminantSizeBounds.exists_common_denominator_log_bounds d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) +
        1) ^ 4)
    (exists_quartic_reduced_representative d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (hLast.trans hgLe) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have hdLeG : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _

end ArithBounds.ProjectiveEstimates.OrderedLevels
