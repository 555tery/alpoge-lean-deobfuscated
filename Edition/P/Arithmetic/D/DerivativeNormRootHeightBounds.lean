/- Reading edition
Combines norm degree and coefficient bounds with a polynomial root estimate to control
heights of derivative norm roots and compares the resulting complexity constants.
-/

import P.Arithmetic.E.ExplicitHeightParameterInequalities
import P.Arithmetic.V.VectorFieldDerivativeHeights
import P.Arithmetic.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial AuxiliaryTheory
open D (scaledPrimeThreshold)
open HeightElimination (logHouse)

section
variable {F : Type} [Field F] [NumberField F]

theorem height_root_derivative_norm_le (hS : normDegreeAndHouseBounds) (hR : RootHeightBoundFromLogHouse) {a N :
    ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) {ParameterInputIndex : (𝓞 F)[X][X]}
    (hG : RectangleRepresentation a N ParameterInputIndex) {Λ : ℝ} (hΛ : Control ParameterInputIndex Λ) (hNLattice :
        (N : ℝ) ≤ Λ) (hNonzero : norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex)) ≠ 0)
    {t : F} (ht : (norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex))).eval t = 0) :
    StatementData.ht t ≤ 2 * ((a * N ^ 2 : ℕ) + 1) * (1 + base_proof a N 1 ^ 4 * (1 + 2 * Λ)) := by
  have h0 : 0 ≤ Λ := (Nat.cast_nonneg N).trans hNLattice
  have hMapEq12 : (norm2 ParameterInputIndex (derivative ParameterInputIndex)).map (algebraMap (𝓞 F) F) =
      norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex)) := by
    rw [derivative_map]
    exact D.map_adjoin_root_norm_mk (mapRingHom (algebraMap (𝓞 F) F)) hG.monic _
  have hc : ∀ i, (derivative ParameterInputIndex).coeff i = ParameterInputIndex.coeff (i + 1) * C ((i : 𝓞 F) + 1) := fun i => by
    rw [coeff_derivative]; simp
  have hb : Control (derivative ParameterInputIndex) (2 * Λ) := fun i j => by
    rw [hc, coeff_mul_C]
    by_cases hi : i < N
    · have h₁ := D.log_house_integral_mul_le ((ParameterInputIndex.coeff (i + 1)).coeff j) ((i : 𝓞 F) + 1)
      have h₂ := D.log_house_nat_cast_add_one_le (F := F) i
      have h₃ : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have h₄ := hΛ (i + 1) j
      unfold logHouse at h₄ ⊢
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := ParameterInputIndex) (by rw [hG.deg]; omega)]
      simp [logHouse, house, h0]
  obtain ⟨hdeg, hAtomCount2⟩ := hS a N F ParameterInputIndex (derivative ParameterInputIndex) (2 * Λ) ha hN hG
    ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
    (fun i => by
      rw [hc]
      exact (natDegree_mul_C_le _ _).trans ((hG.wt _).trans (Nat.mul_le_mul_left _ (by omega))))
    (fun i j => (hΛ i j).trans (by linarith)) hb
  exact hR _ F _ t _ (fun h => hNonzero (by rw [← hMapEq12, h, Polynomial.map_zero])) hdeg hAtomCount2 (by rw [hMapEq12]; exact ht)

end

theorem base_bound_comparisons {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hBasicBound : 1 ≤ d) :
    base_proof a N 1 ≤ base_proof a N d ∧ 0 ≤ base_proof a N 1 ∧ (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ base_proof a N d ^ 3 ∧
      2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ base_proof a N d ∧ 120 * (d : ℝ) ≤ base_proof a N d ∧ (N : ℝ) ≤ base_proof a N d ∧
      (combinedStageValue a N : ℝ) + 1 ≤ base_proof a N d ^ 2 ∧ base_proof a N d ≤ (scaledPrimeThreshold (2 * a * N) N d : ℝ) ∧
      20 * ((max a d : ℕ) : ℝ) ≤ base_proof a N d := by
  obtain ⟨-, k₂, -, k₄, hTwoAux, -, hLiftFive, kEight⟩ := prime_threshold_complexity_bounds ha hN hBasicBound
  have hBc : base_proof a N d = ((30 * a * N ^ 2 * d : ℕ) : ℝ) := by unfold base_proof; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hBasicBound
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB1 : base_proof a N 1 ≤ base_proof a N d := by
    unfold base_proof; rw [Nat.cast_one]; exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have hB0 : 0 ≤ base_proof a N 1 := by unfold base_proof; positivity
  have hBLe : (10 * ((2 * N : ℕ) : ℝ) * d) ^ 3 ≤ base_proof a N d ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    unfold base_proof
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have hB5 : 2 * (((a * N ^ 2 : ℕ) : ℝ) + 1) ≤ base_proof a N d := by
    refine le_trans ?_ hB1
    unfold base_proof
    push_cast
    have : (N : ℝ) ^ 2 ≤ a * N ^ 2 := le_mul_of_one_le_left (by positivity) ha'
    nlinarith
  have hBAux : 120 * (d : ℝ) ≤ base_proof a N d := by rw [hBc]; exact_mod_cast kEight
  have hBN : (N : ℝ) ≤ base_proof a N d := by rw [hBc]; exact_mod_cast hLiftFive
  have hB2 : (combinedStageValue a N : ℝ) + 1 ≤ base_proof a N d ^ 2 := by rw [hBc]; exact_mod_cast k₂
  have hkMul : base_proof a N d ≤ (scaledPrimeThreshold (2 * a * N) N d : ℝ) := by rw [hBc]; exact_mod_cast k₄
  have hBaseAux7 : 20 * ((max a d : ℕ) : ℝ) ≤ base_proof a N d := by rw [hBc]; exact_mod_cast hTwoAux
  exact ⟨hB1, hB0, hBLe, hB5, hBAux, hBN, hB2, hkMul, hBaseAux7⟩

end ArithmeticCore.EffectiveDiophantineBounds
