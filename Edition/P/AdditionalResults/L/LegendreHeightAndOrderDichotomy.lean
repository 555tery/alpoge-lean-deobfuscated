/- Reading edition
Derives the Legendre formula for the j-invariant and combines radical, discriminant, and
height estimates to bound either the cyclic subgroup order or the j-height.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.T.TwoTorsionFrameExistence
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LegendreArithmeticReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.F.LegendreHeightReduction

open CyclicIsogenyBounds CyclicIsogenyBounds.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem hEntry2 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e2_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem third_root_sub_second_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem lambda_ne_zero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (e2_zero fr) (hEntry2 fr)

theorem lambda_ne_one (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := hEntry2 fr
  have h2 := third_root_sub_second_ne_zero fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem hSizeBound10 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem b_invariants_eq_roots (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have hrZeroCond := hSizeBound10 fr 0
  have r1 := hSizeBound10 fr 1
  have r2 := hSizeBound10 fr 2
  have hDiffNe5 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hSubNe6 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hRootOneZeroRelation : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ hDiffNe5 (by linear_combination r1 - hrZeroCond)
  have hRootTwoZeroRelation : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ hSubNe6 (by linear_combination r2 - hrZeroCond)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination hRootTwoZeroRelation - hRootOneZeroRelation)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have hScaleEq22 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at hRootOneZeroRelation; linear_combination hRootOneZeroRelation
  refine ⟨v2, hScaleEq22, ?_⟩
  rw [v2, hScaleEq22] at hrZeroCond
  linear_combination hrZeroCond

theorem j_eq_legendre [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, hScaleEq22, v6⟩ := b_invariants_eq_roots fr
  have hDiffNe5 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hSubNe6 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hBfourEq : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination hScaleEq22 / 2
  have hFourBEquiv : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have slotLabels : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, hBfourEq]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, hBfourEq, v6] at hFourBEquiv
      rw [v2, hBfourEq, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * hFourBEquiv
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, slotLabels, hΔ]
  unfold Frame.lam
  have hRootDiffNeZero : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one hDiffNe5]
  field_simp
  ring

end Frames

theorem height_bound_of_radical_and_discr (a D k M ν routing_lower_bound hStabFinite R hrZeroCond ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (hScaleBound44 : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (hNuBound4 : k * ν ≤ 1) (hLogTwo3 : 0 ≤ routing_lower_bound) (hMonotoneBound : routing_lower_bound ≤ hStabFinite)
    (hOneLeH8 : 1 ≤ hStabFinite) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : hrZeroCond ≤ D * R)
    (hInput28 : R ≤ routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound))
    (hRhoBound24 : ρ ≤ D * (2 * M + hStabFinite + D * R + D ^ 3 * ((10 * (h + 1) + 50 * hStabFinite) / k + M)))
    (hU : h ≤ a * (1 + hrZeroCond + ρ)) :
    102 * (h + 1) ≤ k * M * hStabFinite := by
  have hkPos : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * hStabFinite) / k with hDataZ
  have hZNonneg : 0 ≤ Z := by positivity
  have hkZEq : k * Z = 10 * (h + 1) + 50 * hStabFinite := by rw [hDataZ]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have hOneLeDFour : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + hrZeroCond + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + hStabFinite + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have hDMulLeDFourMul : D * (2 * M + hStabFinite) ≤ D ^ 4 * (2 * M + hStabFinite) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have hDExpand : D * (2 * M + hStabFinite + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + hStabFinite) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [hDExpand] at hRhoBound24
    nlinarith
  have hSumNonneg : 0 ≤ 1 + 2 * R + 3 * M + hStabFinite + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + hStabFinite + Z) := by
    calc h ≤ a * (1 + hrZeroCond + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + hStabFinite + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + hStabFinite + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + hStabFinite + Z) := mul_le_mul_of_nonneg_right hScaleBound44 hSumNonneg
  have hkRLe : k * R ≤ k * hStabFinite + 24 * (2 * (h + 1) + 20 * hStabFinite) := by
    have s1 : k * R ≤ k * (routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound)) := mul_le_mul_of_nonneg_left hInput28 hkPos.le
    have s2 : k * (routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound)) = k * routing_lower_bound + (k * ν) * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) := by ring
    have hkNuMulLe : (k * ν) * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) ≤ 1 * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) :=
      mul_le_mul_of_nonneg_right hNuBound4 (by positivity)
    have hkMulLe : k * routing_lower_bound ≤ k * hStabFinite := mul_le_mul_of_nonneg_left hMonotoneBound hkPos.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * hStabFinite) + 106 * (h + 1) + 1010 * hStabFinite := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * hStabFinite + k * Z := by linarith
    rw [hkZEq] at this
    linarith
  have hML : 1 ≤ M * hStabFinite := by nlinarith
  have m1 : M ≤ M * hStabFinite := le_mul_of_one_le_right (by linarith) hOneLeH8
  have hLeMMul : hStabFinite ≤ M * hStabFinite := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * hStabFinite) ≤ k * (7 * (M * hStabFinite)) := mul_le_mul_of_nonneg_left (by linarith) hkPos.le
  have h4 : 1024 * (M * hStabFinite) ≤ k * (M * hStabFinite) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem core_threshold_le_order_cutoff (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.towerBound4 k) ^ 9 ≤ k ^ k1_2 := by
  unfold Core.towerBound4 k1_2
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem j_height_bound_of_lambda_bound (k : ℕ) (hk : 1024 ≤ k) (hj h hStabFinite : ℝ) (hOneLeH8 : 1 ≤ hStabFinite)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.towerBound4 k : ℝ) * hStabFinite) :
    hj ≤ (k : ℝ) ^ k1_2 * hStabFinite := by
  have hLog6912LeNine : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hExpNine : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hExpNine]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.towerBound4 k : ℝ) with hMDef
  have p0 : 1 ≤ k * M * hStabFinite := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * hStabFinite) := by linarith
  have p2 : 15 * (k * M * hStabFinite) ≤ k * (k * M * hStabFinite) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hkSqMulMLePow : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ k1_2 := by
    have : k * (k * Core.towerBound4 k) ≤ k ^ k1_2 := by
      unfold Core.towerBound4 k1_2
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hMDef]
    exact_mod_cast this
  calc hj ≤ k * (k * M * hStabFinite) := p1.trans p2
    _ = (k * (k * M)) * hStabFinite := by ring
    _ ≤ (k : ℝ) ^ k1_2 * hStabFinite := mul_le_mul_of_nonneg_right hkSqMulMLePow (by linarith)

theorem one_le_log_six_mul {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end CyclicIsogenyBounds.F.LegendreHeightReduction

namespace CyclicIsogenyBounds.F

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G NumberField IsDedekindDomain

theorem order_or_j_height_of_lambda_height : OrderOrJHeightFromLambdaHeight := by
  intro hBoundInput hReduction A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ stripRegion A B (Module.finrank ℚ K) ^ k1_2
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := auxiliary_bound_ge_1024 hA B hd
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have hCompat47 : AdmissibleSetup W N T := ⟨hNPos, hT, hσ⟩
    obtain ⟨fr⟩ := frame_exists K W
    have h1 := hReduction A B hA hU K W N T hCompat47 hN fr
    have hj := LegendreHeightReduction.j_eq_legendre fr
    have h2 := affine_height_embedding_invariance K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := hBoundInput (AlgebraicClosure K) fr.lam (LegendreHeightReduction.lambda_ne_zero fr) (LegendreHeightReduction.lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact LegendreHeightReduction.j_height_bound_of_lambda_bound _ hk _ _ _ (LegendreHeightReduction.one_le_log_six_mul hNPos) h3 h1

theorem lambda_height_of_arithmetic_bounds : LambdaHeightFromArithmeticBounds := by
  intro hHeightInput hFieldTransfer2 hAuxBound hInput28 hRhoBound24 A B hA hU K _ _ W _ N T hCompat47 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := auxiliary_bound_ge_1024 hA B hd
  have hNPos : 0 < N := hCompat47.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  generalize hkDef2 : stripRegion A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeH8 := LegendreHeightReduction.one_le_log_six_mul hNPos
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight2 fr.lam + 1 := rfl
  have hh := HeightElimination2.affineHeight_nonneg fr.lam
  have hK0 : fr.lambdaInSplittingField ≠ 0 := fun h => LegendreHeightReduction.lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lambdaInSplittingField ≠ 1 := fun h => LegendreHeightReduction.lambda_ne_one fr (congrArg Subtype.val h)
  let lambdaInAdjoin : ratAdjoin fr.lambdaInSplittingField := ⟨fr.lambdaInSplittingField, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hLambdaNeZero : lambdaInAdjoin ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hLambdaNeOne : lambdaInAdjoin ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hLambdaUniformBound := hU (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin hLambdaNeZero hLambdaNeOne
  have hLambdaHeightEq : affineHeight2 lambdaInAdjoin = affineHeight2 fr.lam := by
    have a := affine_height_embedding_invariance (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) lambdaInAdjoin
    have b := affine_height_embedding_invariance (PrimeFieldClosure2 W) (AlgebraicClosure K) (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) fr.lambdaInSplittingField
    have a' : affineHeight2 fr.lambdaInSplittingField = affineHeight2 lambdaInAdjoin := a
    have b' : affineHeight2 fr.lam = affineHeight2 fr.lambdaInSplittingField := b
    exact (b'.trans a').symm
  rw [hLambdaHeightEq] at hLambdaUniformBound
  have hOneLeAdjoinDegree : 1 ≤ Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) := Module.finrank_pos
  have hAdjoinDegreeLe : Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) ≤ Module.finrank ℚ (PrimeFieldClosure2 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (ratAdjoin fr.lambdaInSplittingField).val.toLinearMap) Subtype.val_injective
  have hd' := hHeightInput K W
  have hfr := hFieldTransfer2 (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) lambdaInAdjoin hLambdaNeZero hLambdaNeOne
  have hr0 := (hAuxBound (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin hLambdaNeZero hLambdaNeOne).1
  have hR := (hAuxBound (PrimeFieldClosure2 W) fr.lambdaInSplittingField hK0 hK1).1
  have hOneLeF2 := hInput28 K W N T hCompat47 fr
  have hNormSq2 := hRhoBound24 K W N T hCompat47 fr k hk
  rw [hH] at hOneLeF2 hNormSq2 ⊢
  have hDegreeRadicalLe : (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) * normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin ≤
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := hfr
  generalize Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) = n0 at *
  generalize Module.finrank ℚ (PrimeFieldClosure2 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have hOneLeBaseDegree : (1 : ℝ) ≤ n0 := by exact_mod_cast hOneLeAdjoinDegree
  have hBaseDegreeLe : (n0 : ℝ) ≤ d' := by exact_mod_cast hAdjoinDegreeLe
  have hDegreeLeSixMul : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases hNormSq2 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.towerBound4 k : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) hOneLeH8
    nlinarith
  · exfalso
    have h1 := LegendreHeightReduction.core_threshold_le_order_cutoff k hk
    have h2 : (16 * Core.towerBound4 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.towerBound4 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have hScaleBound44 : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hBaseDegreeLe B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) hDegreeLeSixMul _
      have hScaledPowLeK : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← hkDef2]; exact Nat.le_ceil _
      have slotLabels : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have hDegreeProductLePow : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 slotLabels) (by linarith)
      have hPowLeSixDegreePow : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have hNuBound4 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hkPowSixLeN : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold k1_2; norm_num)) hN)
        exact_mod_cast this
      have hkLeSixthRoot : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hkPowSixLeN (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 hkLeSixthRoot
    have hLogTwo3 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hMonotoneBound : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hRadicalLeDegreeMul : normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin ≤ (d' : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := by nlinarith
    have key := LegendreHeightReduction.height_bound_of_radical_and_discr (A * (n0 : ℝ) ^ B) d' k (Core.towerBound4 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField) (normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin)
      (normalizedLogDiscriminant (ratAdjoin fr.lambdaInSplittingField)) (affineHeight2 fr.lam) (by positivity) (by linarith) hScaleBound44 hk' hM (by positivity) hNuBound4 hLogTwo3 hMonotoneBound
      hOneLeH8 hh hR hRadicalLeDegreeMul hOneLeF2 h hLambdaUniformBound
    have : 0 ≤ affineHeight2 fr.lam + 1 := by linarith
    linarith

theorem order_or_j_height_reduction : TwoTorsionFieldDegreeBound → G.WeightedRadicalMonotonicity → G.NormalizedLogRadicalFormula → G.LegendreJHeightBound → IntegralScalingHeightBound :=
  fun hd hf hr hj _ hInput28 hRhoBound24 => order_or_j_height_of_lambda_height hj (lambda_height_of_arithmetic_bounds hd hf hr hInput28 hRhoBound24)

end CyclicIsogenyBounds.F
