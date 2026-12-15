/- Reading edition
Bounds parameters in the arithmetic encoding and derives logarithmic height estimates for
integer products, algebraic norms, and small integer coefficients.
-/

import P.Arithmetic.H.HeightBoundEliminationSetup
import P.Arithmetic.N.NumberFieldVanishingTransferBounds

section

namespace ArithBounds

open NumberField

theorem StatementData.FieldInequalityAt.mono {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : StatementData.FieldInequalityAt d ε A) :
    StatementData.FieldInequalityAt d ε' A := by
  intro F _ _ hF x h0 h1
  have := mul_le_mul_of_nonneg_right hε (ArithmeticCore.logarithmic_radical_nonneg x)
  linarith [h F hF x h0 h1]

theorem encode_lower_bounds {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ∧
        50 * d ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m κ ∧
      ∀ j < d + 1, ArithmeticCore.HeightElimination.vanishingOrders d s l m κ j ≤
          ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1) +
      ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) := by
    unfold ArithmeticCore.HeightElimination.baseMultiplicity; positivity
  have h2 : 100 * d * r ^ 4 ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : ArithmeticCore.HeightElimination.baseMultiplicity m * (l + s + 1) +
      ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) ≤
      ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj.le))

theorem scaled_sum_le_next_weight {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    7 * d * ∑ i ∈ Finset.range j, ArithmeticCore.HeightElimination.degreeStepFactor d κ (i + 1) ≤
        ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1 + 1) =
        8 * d * ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := by
      unfold ArithmeticCore.HeightElimination.degreeStepFactor; ring
    have := Nat.le_mul_of_pos_left (ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem weight_mono {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) :
    ArithmeticCore.HeightElimination.degreeStepFactor d κ i ≤ ArithmeticCore.HeightElimination.degreeStepFactor d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem weight_succ_lower_bound {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) :
    8 * d * (κ + 1) ≤ ArithmeticCore.HeightElimination.degreeStepFactor d κ (j + 1) := by
  simpa [ArithmeticCore.HeightElimination.degreeStepFactor] using weight_mono hd κ (show 1 ≤ j + 1 by omega)

theorem integerLogHeight_nonneg2 (x : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight x :=
  Real.log_nonneg (le_max_left _ _)

theorem logHouse_nonneg {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ ArithmeticCore.HeightElimination.logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem one_le_onePlusLogAbsDiscriminant (F : Type) [Field F] [NumberField F] :
    1 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg this
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  linarith

theorem integerLogHeight_mul_le (x y : ℤ) : ArithmeticCore.integerLogHeight (x * y) ≤ ArithmeticCore.integerLogHeight x +
    ArithmeticCore.integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_norm_le_house_pow_finrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← Algebra.coe_norm_int x]
    simp
  rw [h, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ,
    ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem integerLogHeight_norm_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * ArithmeticCore.HeightElimination.logHouse x := by
  unfold ArithmeticCore.integerLogHeight ArithmeticCore.HeightElimination.logHouse
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
    (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le_house_pow_finrank x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem logHouse_intCast_le_two {F : Type} [Field F] [NumberField F] {c : ℤ} (hc : |c| ≤ 3) :
    ArithmeticCore.HeightElimination.logHouse (c : 𝓞 F) ≤ 2 := by
  have h1 : house ((c : 𝓞 F) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : canonicalEmbedding F ((c : 𝓞 F) : F) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house ((c : 𝓞 F) : F)) by positivity)
  have h3 : max 1 (house ((c : 𝓞 F) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold ArithmeticCore.HeightElimination.logHouse
  linarith

end ArithBounds
