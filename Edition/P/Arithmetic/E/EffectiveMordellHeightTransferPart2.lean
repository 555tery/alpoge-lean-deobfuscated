/- Reading edition
Establishes the required prime selection bound and base supplement, then transfers height
estimates to superelliptic equations and smooth plane curves.
-/

import P.Arithmetic.E.EffectiveMordellHeightStatements
import P.Arithmetic.E.ExplicitGrowthPowerEstimatesPart2
import P.PrimeSelection.U.UniformPrimeSelectionConsequencesPart2
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssemblyPart2
import P.Arithmetic.L.LiftFamilyFromPreliminaryEstimates
import P.Arithmetic.C.CoordinateVanishingImpliesPrimeSelection
import P.Arithmetic.R.ResultantCoefficientHouseBound
import P.Arithmetic.L.LargeHeightAuxiliaryAssembly
import P.Arithmetic.I.InstanceSizePolynomialBound
import P.Arithmetic.C.CurveHeightMultiplierPolynomialBound
import P.Arithmetic.S.SuperellipticPackaging
import P.Arithmetic.S.SmoothPlaneCurveReduction
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Arithmetic.E.ExplicitCubicLiftBound
import P.Arithmetic.E.EmbeddingProductNonvanishing
import P.Arithmetic.M.MainBoundAssemblyFromLiftBound

noncomputable section
namespace ArithmeticCore.EffectiveMordell3
open NumberField Polynomial D E ControlledApproximation

def amplifiedCardBound (a N d : ℕ) : ℕ := PrimeBounds.amplifiedGrowth (PrimeBounds.scaledGrowth PrimeBounds.explicitGrowth) (10 * d) 1 2
  (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d))

theorem prime_selection_bound_holds (a N d : ℕ) (hd : 1 ≤ d) : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d)
    (max (amplifiedCardBound a N d) ((10 ^ 4 * complexityBlockSize a N d ^ 8 * (amplifiedCardBound a N d + 1)) ^ 2))
    ((amplifiedCardBound a N d + 1 + 1) * complexityBlockSize a N d) := by
  have hIntegralBound6 := PrimeBounds.lengthToSelectionReduction_holds PolynomialElimination.extend_from_bounded_grid _ (PrimeBounds.apply_rule_with_height @PrimeBounds.local_estimate _
    (PrimeBounds.rule_of_scale_and_sizes PrimeBounds.choose_scale (PrimeBounds.realize_sizes_of_lifts @E.PrimeLifting.provide_lifts)))
  have h5 := five_le_bound a N d
  have hBound5 := five_mul_le_bound a N d
  have hkBound2 : scaledPrimeThreshold a N d ≤ complexityBlockSize a N d := le_trans (Nat.le_self_pow (by norm_num) _) (number_field_vanishing_reduction.1 _)
  have hLeSelfPow : complexityBlockSize a N d ≤ complexityBlockSize a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have hkAux : 1000 * complexityBlockSize a N d ≤ PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d) := by unfold PositivelyHomogeneous.hSecondCoord; omega
  have hι : Fintype.card (PositivelyHomogeneous.ExtendedIndex2 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (PositivelyHomogeneous.RelationIndex (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := hIntegralBound6 (PositivelyHomogeneous.ExtendedIndex2 (Fin 5 × Fin d) Unit 1) (PositivelyHomogeneous.RelationIndex (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := coordinate_vanishing_to_prime_selection (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (complexityBlockSize a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact number_field_vanishing_reduction.2 d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg (x : F) : 0 ≤ StatementData.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_abs_discr_nonneg43 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem one_le_curve_complexity (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : 1 ≤ curveComplexity G α β lam := by
  have h₁ : 0 ≤ nestedCoeffHeightSum G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _
  have h₂ : 0 ≤ multivariateCoeffHeightSum lam := Finset.sum_nonneg fun _ _ => ht_nonneg _
  unfold curveComplexity
  linarith [ht_nonneg α, ht_nonneg β, log_abs_discr_nonneg43 F]
end

theorem curve_height_multiplier_succ_bound : HeightBoundStatement fun a N d => explicitHeightThreshold a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := one_le_curve_complexity G α β lam
  change (((explicitHeightThreshold a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam < _ at hlt
  refine auxiliary_construction_holds resultant_coeff_bound_holds explicit_lift_bound_holds a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem weighted_parameter_height_bound : WeightedHeightLinearDegreeExponents := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (additional_window_estimate_of_laws curve_height_multiplier_succ_bound single_witt_witness embedding_product_nonvanishing_holds (prime_selection_bound_holds a N d hOneLeD16) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_curve_complexity G α β lam)))
  obtain ⟨hK, -, hk⟩ := block_size_and_card_bounds a N d ha hN hOneLeD16
  have hc := height_threshold_bound a N d ha hN hOneLeD16
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : ImportedBelow _ _ (amplifiedCardBound a N d) := amplified_growth_power_bound hOneLeD16 hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize amplifiedCardBound a N d = T at hT ⊢
  generalize complexityBlockSize a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : ImportedBelow X 36 K := ⟨hK⟩
  have hIndexJ := (((ImportedBelow.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.succ_of_scale_by_q h2)).pow 2
  have hmax : ImportedBelow X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (hIndexJ.mono h2 (by omega)).le⟩
  have hQ : ImportedBelow X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.succ_of_scale_by_q h2).succ_of_scale_by_q h2).mul hK').mono h2 (by omega)
  exact ((((ImportedBelow.mk hc).succ_of_scale_by_q h2).mul ((hmax.add h2 hQ).succ_of_scale_by_q h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (hWAuxiliary : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ hWAuxiliary).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem superelliptic_parameter_height_bound : sourceSuperelliptic := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf hfBound s t hst
  obtain ⟨G, α, β, lam, hD, hS, hCoeffBound15⟩ := superelliptic_packaging_add_two N m a F hN ha hm f hf hfBound
  have hT := weighted_parameter_height_bound a N d F hd G α β lam hD s t (hCoeffBound15 s t hst)
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD16
  have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ univariateCoeffHeightSum f := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (log_abs_discr_nonneg43 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [ht_nonneg t]) (one_le_pow₀ (by linarith)))

theorem smooth_plane_ratio_height_bound : sourceSmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hCoeffBound15⟩ := plane_curve_packaging_sixth_power N F hN G hG
  have hT := weighted_parameter_height_bound 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ multivariateCoeffHeightSum G := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hL := log_abs_discr_nonneg43 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hMulDegree : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hOneLeD16)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT hMulDegree ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hXPowNonneg : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hCoeffBound15 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg t])))

end ArithmeticCore.EffectiveMordell3
