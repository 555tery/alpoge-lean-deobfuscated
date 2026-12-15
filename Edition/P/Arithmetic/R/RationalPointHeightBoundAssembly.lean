/- Reading edition
Combines polynomial estimates for reduction constants and parametrization heights with a
Witt vanishing hypothesis to derive the rational point coordinate height bound.
-/

import P.Arithmetic.R.RootLiftingHeightContradiction
import P.Arithmetic.I.IntegralModelReductionMultiplier
import P.NumberFields.E.ExplicitCurveAndPlaneHeightBounds
import P.Arithmetic.C.ConditionalPlaneHeightConclusion

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberFields PlaneModel2
open D (hCompat8 degreeBound17 baseMultiplicity)

theorem parameter_bounds_of_sum_ge_sixteen {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : hCompat8 a N ≤ s ^ 8 ∧ scaledMonicPolynomial a N + 1 ≤ s ^ 15 ∧
    eliminationHeightConstant a N + 1 ≤ s ^ 10 ∧ combinedHeightConstant a N + degreeSixteenBound a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : hCompat8 a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold hCompat8 degreeBound17 baseMultiplicity
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : scaledMonicPolynomial a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold scaledMonicPolynomial normCoeffBoundConstant
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold eliminationHeightConstant
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold combinedHeightConstant degreeTwentyFourSummand equalDegreeTwentyFourSummand degreeSixteenBound
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem parameter_input_le_delta_pow {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ hCompat8 (28 * δ ^ 9) N ^ g) :
    auxiliary_arithmetic_input scaledMonicPolynomial eliminationHeightConstant combinedHeightConstant degreeSixteenBound (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have hGrowth : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have hFour : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have hSixteenLe : 16 ≤ s := by omega
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels⟩ := parameter_bounds_of_sum_ge_sixteen hs hSixteenLe
  have widthFactor : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold auxiliary_arithmetic_input; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ hSixteenLe
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem height_le_pow_mul_add {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have hMulLeftLe : 1 ≤ x ^ e := one_le_pow₀ h1
  have hMulRightLe : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have hGrowth10 : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [hMulRightLe]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have prodB : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have b1 : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have b2 : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left b1 hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have first_index_card_le_two_pow_T : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) hMulLeftLe
  have first_construction_cost_le_size : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) hGrowth10).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have first_size_le_two_pow_T := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem combined_exponent_le_two_pow {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem all_degrees_mordell_of_witt (hC : uniformWittVanishing) : sourceMordell := by
  intro δ K _ _ i G H hdeg hHigh hH P hP j
  obtain ⟨N, hN, G', α, β, lam, hData4, hDerivAux, hPeriod⟩ := auxiliary_bound_of_extension_data exists_plane_model_with_height_bounds ramified_place_uniformizer_representation
    (adapted_generator_reduction finite_place_bounds_and_integrality local_derivative_estimate (pole_clearing_from_local_derivative local_derivative_estimate) ramified_place_uniformizer_representation iterated_derivative_numerator_bound) bounded_integral_generator_equation
    exists_shift_large_norm_denominator planeModelNormBound_holds δ K i G H hdeg hHigh hH
  obtain ⟨B, hB, hRelation⟩ := hC _ (D.five_le_curve_bound (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := hData4.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hHNonneg : 0 ≤ H := (D.TranscendenceBasisAlgSize.height_nonneg4 _).trans (hH 0)
  have hT := one_le_field_constant2.trans (field_constant_le_source_constant K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + fieldConstant2 K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + sourceFieldTerm K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (field_constant_le_source_constant K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (parameter_input_le_delta_pow hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := combined_exponent_le_two_pow rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases hPeriod P hP j with h | ⟨s, t, hst, h⟩
  · exact height_le_pow_mul_add (C := 1) (t := StatementData.ht (P j)) hx hHNonneg hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.TranscendenceBasisAlgSize.height_nonneg4 (P j)]) (one_le_pow₀ (by linarith))))
  · exact height_le_pow_mul_add hx hHNonneg hT (Nat.cast_nonneg _) hb he (hDerivAux.trans hfe)
      (parameter_height_le_of_reductions integral_model_reduction_holds compatible_torsion_basis_height_elimination nondegenerate_reduction_bound lift_nonvanishing_bound_pow_sixteen D.single_witt_witness (hRelation K) hData4 hst) h

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
