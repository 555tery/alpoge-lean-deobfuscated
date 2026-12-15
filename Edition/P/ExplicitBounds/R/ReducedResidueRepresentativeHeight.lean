/- Reading edition
Constructs an algebraic integer congruent to a given one modulo a nonzero integer and
bounds its logarithmic house using the field discriminant.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.I.IntegralCoordinatesAndSmallResidues

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

private theorem self_le_growth4 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))

private theorem self_le_growth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (self_le_growth4 hG _)

private theorem quartic_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact self_le_growth_iterate hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))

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

theorem ForwardStepInputs.reduced_representative_exists : holdsAfterForwardStep EffectiveChain.reducedRepresentativeExists := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := exists_small_residue_representative _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ onePlusLogAbsDiscriminant F := zero_le_one.trans
      (PeriodBounds.QuotientAndDeterminantSizeBounds.one_le_log_discr_bound (F := F))
  have h1 := coordinate_height_factor_quartic_le (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast quartic_le_next_growth h (finrank ℚ F)
  gcongr
  exact h1.trans h2

end ArithBounds.ProjectiveEstimates.OrderedLevels
