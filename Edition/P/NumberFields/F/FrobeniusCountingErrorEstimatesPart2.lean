/- Reading edition
Combines bounds on Witt homomorphisms over selected primes with mass, exponential decay,
and approximation estimates to establish the Frobenius counting reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.Arithmetic.D.DegreeCompatibilityFromEstablishedLawsPart2
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField

private theorem mass_le_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    EffectiveMixedShimuraModelForm.mass2 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold EffectiveMixedShimuraModelForm.mass2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_over_primes_le_card_mul_dim (hSetup19 : WittHomCountBounds) {A : LocalExpansionData} (W : Finset A.pairConsistencyIndicator)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.pairConsistencyIndicator) : Set A.pairConsistencyIndicator).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.pairConsistencyIndicator) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (hSetup19 A.F).1 q _
  unfold LocalExpansionData.dim
  exact_mod_cast key

private theorem scaled_exp_neg_le_inv_cuberoot {t J : ℝ} (hIndexJ : 100 ≤ J) (hExpLe26 : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hJPos : 0 < J := by linarith
  have hInvJNonneg : 0 ≤ J⁻¹ := inv_nonneg.2 hJPos.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hIndexJ
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hExpLe26 10
  have hExpEqPow2 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have hPenaltyBound : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem pow_five_le_half_rpow_eleven_halves {J : ℝ} (hIndexJ : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hJPos : 0 < J := by linarith
  have hTwoLeSqrtJ : 2 ≤ √J := (Real.le_sqrt (by norm_num) hJPos.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hJPos]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hJPos 5]

private theorem inverse_power_sum_le_half_inv_U_pow_five {t U n : ℝ} (hU : 100 ≤ U) (hTenNLe2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hUPos2 : 0 < U := by linarith
  have hUnitNondegenerate : 1 ≤ U := by linarith
  have hOneLeT4 : 1 ≤ t := (one_le_pow₀ hUnitNondegenerate).trans hUt
  have htPos : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hUPos2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ hUnitNondegenerate (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have hExpEqPow2 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hUPos2.le hsq htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have hFourLeUPow : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ hUnitNondegenerate (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hUPos2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hFourLeUPow (by positivity)
      _ = U ^ 60 := by ring
  have hPenaltyBound : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htPos (by positivity)]
    linarith
  have hDivSumEq : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem scaled_M_add_error_le_half_bound {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hTenNLe2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hKappaNonneg8 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hIndexJ : 0 ≤ J) (hV : 1 ≤ V) (hZNonneg3 : 0 ≤ z)
    (hZLe6 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hUPos2 : 0 < U := by linarith
  have hOneLeT4 : 1 ≤ t := by linarith
  have htPos : 0 < t := by linarith
  have hSqJDivLeMulV : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hIndexJ : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hXNonneg : 0 ≤ X := by positivity
  have hXDivCubeNonneg : 0 ≤ X / U ^ 3 := by positivity
  have hThreeLeSqrtT : 3 ≤ √t := (Real.le_sqrt (by norm_num) htPos.le).2 (by linarith)
  have hFactorNonneg : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hThreeLeSqrtT
    linarith
  have hNKappaZLe : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hKappaNonneg8 (by positivity)) hZLe6 hZNonneg3 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hFiftyCubeLeTPow : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hUPos2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ hOneLeT4 (by norm_num)
  have hXDivTPowLe : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hXNonneg (by positivity) hFiftyCubeLeTPow
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hNKappaZLe) hFactorNonneg
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem frobenius_counting_reduction : gridBaseReduction := by
  classical
  intro hSetup19 hAuxBound hProdWeight A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZ
  dsimp only [liftContext, LiftParameters.h, LiftParameters.ε]
  obtain ⟨-, -, hExpLe26, ⟨hWeightBound, -, -⟩, -, -, -, -, -, -, -, -⟩ := hProdWeight hpre
  obtain ⟨hzt, -, hZLe6⟩ := (hAuxBound A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hQLower, -, hQLargeBound, hUScaleBound, hUt⟩ := hpre.par.Q_lower_bound
  have hQPowLeU : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hWeightBound
  have hTenNLe2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hQLargeBound
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := hQPowLeU
  have hQLePow : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hHundredLeU : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have hUnitNondegenerate : (1 : ℝ) ≤ U := by linarith
  have hTenNLeU : 10 * (n : ℝ) ≤ U := by exact_mod_cast hTenNLe2
  have hULeT : (U : ℝ) ≤ t := (le_self_pow₀ hUnitNondegenerate (by norm_num)).trans hUt
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hKW : E.PrimeLifting.levelParameter2 n * 530 ≠ 0 := by unfold E.PrimeLifting.levelParameter2; omega
  have htJ : t ≤ J := (le_self_pow₀ hOneLeT4 hKW).trans hpre.par.level.2.1
  have hHundredLeJ : (100 : ℝ) ≤ J := by linarith
  have hJPos : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hCardUnitMulNLe : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ hOneLeT4 (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ hOneLeT4
  have hZMemSizes : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, hSupportFiber, hIntegral, -, hD, hComparison⟩ := E.DegreeCompatible.degree_compatibility_conclusions.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.hundred_le_lam (fun _ => ⟨hZMemSizes, E.witt_coordinate_laws.2.1 Z _ 0 hZ ()⟩) (Real.rpow_nonneg hJPos.le _) hCardUnitMulNLe hst
  obtain ⟨hBoxSupport, hBoxIntegral, hD'⟩ := S.additionLawsExistIff.box.ext y₀ _ hSupportFiber hIntegral
  have hLambdaEq : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.extendFiltration y₀, _, ⟨hBoxSupport, hBoxIntegral, hD'.trans ?_⟩, ?_⟩
  · rw [hLambdaEq]
    have hZNonneg3 : 0 ≤ z := (sq_nonneg t).trans hzt
    have hUnitSumLe : ∑ α : Unit, EffectiveMixedShimuraModelForm.mass2 n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := mass_le_mul_sum S₀.kappa_nonneg3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hZNonneg3
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (scaled_M_add_error_le_half_bound hHundredLeU hTenNLeU hULeT S₀.kappa_nonneg3
      (hpre.num.ackermannBound2.2.1.trans hpre.num.ackermannBound2.2.2.2) hJPos.le hV1 hZNonneg3 hZLe6 hUnitSumLe)
  · obtain ⟨B, hCardB, hB⟩ := hComparison
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP hPNotMemFilter => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim2
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_over_primes_le_card_mul_dim hSetup19 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hCardB hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (pow_five_le_half_rpow_eleven_halves (by linarith)) hdim
    · unfold IsFrameAtPrime IsFrame2
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hFstNotMemB : P.1 ∉ B := fun h => hPNotMemFilter (Finset.mem_filter.2 ⟨hP, h⟩)
      have hComparisonAtH : E.ModApprox ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (scaled_exp_neg_le_inv_cuberoot hHundredLeJ hExpLe26)⟩
      have h1 : dist (A.A₀.restrictValue P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hFstNotMemB H hComparisonAtH
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.firstStandardForm * ∑ x, (a x : ℝ) :=
        S₀.controlled_approx_of_same_point P.1 hP₀ H a hH.1
      have hEvalEqZeta : S.point2 (fun _ _ => (1 : A.CoordPolynomial)) a P H = S₀.ζ' P.1 H a := by
        have hUnitMatrixEqOne : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.CoordPolynomial)) = 1 := by
          ext
          simp
        rw [IntervalDimensionModel.point2, hUnitMatrixEqOne, (S.cont P hP).spanningFamily.base H a hH.1, hpre.above.zeta]
      rw [LocalExpansionData.reduce_filtration_extension, hEvalEqZeta, hLambdaEq]
      have hDistZetaLe : dist (A.A₀.restrictValue P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.firstStandardForm ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.firstStandardForm.2
      have hLambdaNonneg : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (inverse_power_sum_le_half_inv_U_pow_five hHundredLeU hTenNLeU hUt) hLambdaNonneg
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.restrictValue P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [hDistZetaLe, h2, hX, key, e, e', h3]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
