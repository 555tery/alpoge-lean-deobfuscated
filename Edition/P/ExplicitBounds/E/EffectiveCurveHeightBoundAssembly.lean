/- Reading edition
Combines prime selection, explicit parameter estimates and height transfer inequalities to
derive height bounds for superelliptic equations and smooth plane curves.
-/

import P.ExplicitBounds.N.NullVanishingFromLengthWitnesses
import P.ExplicitBounds.P.PrimeSelectionTransfer
import P.Arithmetic.E.ExplicitCurveHeightStatementsPart4
import P.Arithmetic.E.ExplicitGoodPrimeLengthBounds
import P.ExplicitBounds.I.ImportedPowerBoundsForAuxiliaryHeights
import P.ExplicitBounds.P.PackagedCurveBoundProof
import P.ExplicitBounds.C.CurveHeightMultiplierPowerBound
import P.ExplicitBounds.C.CurveInstanceSizePowerBounds
import P.ExplicitBounds.S.SuperellipticPackagingProof
import P.ExplicitBounds.S.SmoothPlaneCurveHeightReduction
import P.ExplicitBounds.A.AtypicalCoverHeightBoundStatements

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore ArithmeticCore.EffectiveMordell2
open _root_.NumberField Polynomial D E
open ControlledApproximation (WeightedParameterHeightBound)

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_abs_discr_nonneg5 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem one_le_curve_data_height (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) :
    1 ≤ Curves2.dataHeight G α β lam := by
  have h₁ : 0 ≤ nestedCoeffHeightSum G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _
  have h₂ : 0 ≤ multivariateCoeffHeightSum lam := Finset.sum_nonneg fun _ _ => ht_nonneg _
  unfold Curves2.dataHeight
  linarith [ht_nonneg α, ht_nonneg β, log_abs_discr_nonneg5 F]
end

theorem height_transfer_without_error {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hYNonneg6 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ hYNonneg6).trans
        (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
        (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

open PrimeBounds in
theorem explicit_coordinate_vanishing (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ)
    (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k)
    (hs : s ≤ k) : E.coordinateVanishingCriterion ι κ φ n s k (max (explicitGrowth n (amplifiedRuleSystemSize a s n k))
        (combinedScale a s n k))
      (combinedScale a s n k) :=
  DiscreteRules.null_vanishing_of_length_witnesses PolynomialElimination.extend_from_bounded_grid ι κ φ hι hκ hφ ha hak
      hn hnk hs
    (le_max_left _ _) (le_max_right _ _) fun T hGrading hTPow hT3 wf hτ hc hE sp => by
      have h := explicit_good_prime_length T hGrading _ _ wf hτ hc hE sp
      rw [hTPow, hT3] at h
      exact h

def primeSelectionGrowthBound (a N d : ℕ) : ℕ :=
  PrimeBounds.explicitGrowth 2 (amplifiedRuleSystemSize (10 * d) 1 2
      (WeightedHomogenization.sizeBound (instanceSize a N d)))
def primeSelectionAuxiliaryBound (a N d : ℕ) : ℕ := combinedScale (10 * d) 1 2
    (WeightedHomogenization.sizeBound (instanceSize a N d))

theorem number_field_prime_selection_bound (a N d : ℕ) (hd : 1 ≤ d) : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1
    (Curves2.curveSelectionDegreeBound a N d)
    (max (max (primeSelectionGrowthBound a N d) (primeSelectionAuxiliaryBound a N d))
        ((10 ^ 4 * instanceSize a N d ^ 8 * (primeSelectionAuxiliaryBound a N d + 1)) ^ 2))
    ((primeSelectionAuxiliaryBound a N d + 1 + 1) * instanceSize a N d) := by
  have h5 := five_le_selection_size a N d
  have hBoundAux := five_mul_degree_le_selection_size a N d
  have hCurvesLe : Curves2.curveSelectionDegreeBound a N d ≤ instanceSize a N d :=
      le_trans (Nat.le_self_pow (by norm_num) _)
      (IntegralCoordinateTransfer.code_size_satisfies_reduction.1 _)
  have hLeSelfPow : instanceSize a N d ≤ instanceSize a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have hThousandLe : 1000 * instanceSize a N d ≤ WeightedHomogenization.sizeBound (instanceSize a N d) := by
    unfold WeightedHomogenization.sizeBound; omega
  have hι : Fintype.card (WeightedHomogenization.LiftedVar (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (WeightedHomogenization.LiftedEqIdx (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := explicit_coordinate_vanishing (WeightedHomogenization.LiftedVar (Fin 5 × Fin d) Unit 1)
      (WeightedHomogenization.LiftedEqIdx (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (WeightedHomogenization.sizeBound (instanceSize a N d)) (by omega) (by omega)
        (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := WeightedHomogenization.prime_selection_of_field (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1
      (instanceSize a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact IntegralCoordinateTransfer.code_size_satisfies_reduction.2 d (Fin 5) (Fin 2) 2 1
      (Curves2.curveSelectionDegreeBound a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem bound_of_number_field_prime_selection {a N d J₀ Q : ℕ} (hO :
    NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (Curves2.curveSelectionDegreeBound a N d) J₀ Q) :
    WeightedParameterHeightBound a N d (curveHeightMultiplier a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (one_le_curve_data_height G α β lam)
  change StatementData.ht t ≤ ((curveHeightMultiplier a N d * (Q + 1) : ℕ) : ℝ) * Curves2.dataHeight G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hIndexJ : (0 : ℝ) ≤ ((curveHeightMultiplier a N d * (Q + 1) : ℕ) : ℝ) * Curves2.dataHeight G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have hJLeHt : (J₀ : ℝ) ≤ StatementData.ht t := by linarith
  have hc : ((curveHeightMultiplier a N d * (Q + 1) : ℕ) : ℝ) * Curves2.dataHeight G α β lam < StatementData.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, integralModel, m0, z, weightScale, M, hSelectionThresholdLeJ, hDiscriminantTermLeJ, hTauNonneg,
      hz, hρ, hnx, hγ, hExcludedIntegerNe, hMk, hp⟩ :=
    large_height_auxiliary_construction a N d J₀ Q F hd G α β lam hD s t hst hc hJLeHt
  obtain ⟨p, hpp, σ, hPrimeAvoidsExcluded, hkp, -, hUniversalVanishing⟩ :=
      hO F hd J z (Curves2.curveRelations integralModel m0) (fun _ => 0)
      (fun _ => Curves2.witnessWeightBound a N + 1)
    (fun l => weightScale * Curves2.fiveVariableWeights a l) (fun _ => d * Curves2.witnessWeightBound a N *
        weightScale) M hSelectionThresholdLeJ
        hDiscriminantTermLeJ hz hρ
    (fun j _ => ⟨le_trans (base_size_add_one_le_size a N) (size_le_selection_size a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hTauNonneg, hγ⟩)
    hExcludedIntegerNe hMk
  have hk : Curves2.relationWeightCutoff a N < p := lt_of_le_of_lt (size_le_selection_size a N d) hkp
  obtain ⟨productWitness, hProductInNull, hProductEvaluationNe⟩ := Curves2.combine_witt_witnesses a N d
      (Curves2.curveSelectionDegreeBound a N d) p σ integralModel m0 z weightScale hTauNonneg
          (two_mul_degree_mul_size_le_selection_size a N d) fun i => by
    obtain ⟨α', β', reducedLambda, hWittRingAdmissible, hReducedCurveData, hDerivativeNormAtInfinityNe, hxz,
        hx, hm, hLiftedRelationsVanish⟩ := hp p (σ i) hPrimeAvoidsExcluded hkp
    exact Curves2.single_witt_witness a N p hk (integralModel.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' reducedLambda hWittRingAdmissible hReducedCurveData hDerivativeNormAtInfinityNe hxz
      hx hm hLiftedRelationsVanish
  exact hProductEvaluationNe (hUniversalVanishing productWitness hProductInNull)

theorem imported_below_auxiliary_growth_bounds {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : ImportedBelow X 288 (2 * k + 2)) :
    ImportedBelow X (3100000000000000 * d) (PrimeBounds.explicitGrowth 2 (amplifiedRuleSystemSize (10 * d) 1 2 k)) ∧
      ImportedBelow X (154000000 * d) (combinedScale (10 * d) 1 2 k) := by
  have hXGe30 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : ImportedBelow X (527040 * d) (AbcCriteria.amplificationFactor
      (10 * d) 1 2 k) :=
      (hk.pow _).mono h2 (by omega)
  have hE : ImportedBelow X 4608 (PrimeBounds.inputScale 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := auxiliary_height_power_bound hd hX hE
  have ho : E.PrimeLifting.growthParameter 2 * 530 = 1198860 := by
    unfold E.PrimeLifting.growthParameter orderCutoff
    norm_num
  unfold combinedScale amplifiedRuleSystemSize ruleSystemSize auxiliarySize PrimeBounds.explicitGrowth
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize AbcCriteria.amplificationFactor (10 * d) 1 2 k = R at hR ⊢
  generalize PrimeBounds.auxiliaryHeight (50 * d) 2 (PrimeBounds.inputScale 1 k) = D at hD ⊢
  have hm := (ImportedBelow.const (a := 100) hXGe30 2 (by norm_num)).mul (((hR.succ_of_scale_by_q h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((ImportedBelow.const (a := 3) hXGe30 1 (by norm_num)).pow _)).pow _).mono h2
      (by omega),
    (((hm.pow 12).succ_of_scale_by_q h2).mul hR).mono h2 (by omega)⟩

theorem weighted_parameter_height_bound : WeightedHeightLinearDegreeExponents := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hOneLeD4 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := instanceSize_bound a N d ha hN hOneLeD4
  have hc := curve_height_multiplier_bound a N d ha hN hOneLeD4
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨hIndexJ, hQ⟩ : ImportedBelow _ _ (primeSelectionGrowthBound a N d) ∧ ImportedBelow _ _ (primeSelectionAuxiliaryBound a N d) :=
      imported_below_auxiliary_growth_bounds hOneLeD4 hX ⟨hk⟩
  have h := bound_of_number_field_prime_selection (number_field_prime_selection_bound a N d hOneLeD4) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX hIndexJ hQ ⊢
  generalize primeSelectionGrowthBound a N d = J at hIndexJ h
  generalize primeSelectionAuxiliaryBound a N d = Q at hQ h
  generalize instanceSize a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : ImportedBelow X 36 K := ⟨hK⟩
  have hS := (((ImportedBelow.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul
      (hQ.succ_of_scale_by_q h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (one_le_curve_data_height G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((ImportedBelow.mk hc).mul ((((hQ.succ_of_scale_by_q h2).succ_of_scale_by_q h2).mul hK').succ_of_scale_by_q
      h2)).mono h2 (by omega)).le
  · exact max_le (max_le (hIndexJ.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
        (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hYNonneg6 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f')
    (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤
        X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := height_transfer_without_error (T := T - B) (h := h - X ^ k * B) hX hH hL hYNonneg6 hY he hS (by linarith)
      (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem superelliptic_parameter_height_bound : sourceSuperelliptic := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf hPolynomialDegreeEq s t hst
  obtain ⟨G, α, β, lam, hD, hS, hSolutionTransfer⟩ := superelliptic_packaging_holds N m a F hN ha hm f hf hPolynomialDegreeEq
  have hT := weighted_parameter_height_bound a N d F hd G α β lam hD s t (hSolutionTransfer s t hst)
  have hOneLeD4 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD4
  have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ univariateCoeffHeightSum f := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_abs_discr_nonneg5 F) (by positivity)
      (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [ht_nonneg t])
      (one_le_pow₀ (by linarith)))

theorem smooth_plane_ratio_height_bound : sourceSmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hSolutionTransfer⟩ := smooth_plane_reduction N F hN G hG
  have hT := weighted_parameter_height_bound 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hOneLeD4 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ multivariateCoeffHeightSum G := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hL := log_abs_discr_nonneg5 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hFifteenLe : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast hOneLeD4)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT hFifteenLe ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hXPowNonneg : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hSolutionTransfer P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith)
        (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans
          (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg t])))

end ArithBounds.EffectiveMordell2
