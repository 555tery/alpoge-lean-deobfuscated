/- Reading edition
Establishes Frobenius parameter bounds, assembles lifting parameters, and combines Witt
homomorphism counts with approximation and numerical error estimates for the counting
reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.Arithmetic.D.DegreeCompatibilityFromEstablishedLaws
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

open NumberField Module

private theorem rpow_div_twenty_eq_pow {J : ℝ} (hIndexJ : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hIndexJ]
  congr 1
  ring

private theorem spanning_rank_le_field_bound (F : Type) [Field F] [NumberField F] (Ω : BoundedIntegralSpanningFamily F) :
    Ω.r ≤ dual_core_variant F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem frobenius_parameter_bounds : houseConsequenceStatement := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hLamLowerBound, -, hResidualEq, hNumEq, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.hundred_le_lam.hTwentyLeB
  have htLower2 : 11 * (n : ℝ) + 20 ≤ t := h.hundred_le_lam.t_lower_bound.2.1
  have ht20 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hJ20 : (20 : ℝ) ≤ J := h.hundred_le_lam.powerBound3
  have hJNonneg : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.hundred_le_lam.hTPowLargeLeJ
  have hLamEq : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hLamLowerBound]
  have hLamLower : t ^ b ≤ (S.lam : ℝ) := by rw [hLamEq, h.num.lam]; exact Nat.le_ceil _
  have hLamLeTPowSucc : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hLamEq, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) hOneLeT4]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hRpowEq (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, rpow_div_twenty_eq_pow hJNonneg.le]
  have hJEq : J = c ^ 20 := by
    rw [← hRpowEq 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJEq]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hC2Ge : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht20 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ hOneLeT4 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hResUpper : (S.depth5 : ℝ) ≤ c ^ 5 := by
    rw [hResidualEq, h.num.depth5, ← hRpowEq 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hResLower : c ^ 4 ≤ (S.depth5 : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hRpowEq 5 (1 / 4) (by norm_num), ← h.num.depth5, ← hResidualEq, hRpowEq 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hCostUpper : S.sizeLogCost ≤ c ^ 12 := by
    have hsq : (S.depth5 : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hResUpper 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [IntervalDimensionModel.sizeLogCost, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hC2Ge (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hCostNonneg : 0 ≤ S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost, hc₀]; positivity
  have hCostJ3 : S.sizeLogCost ≤ J ^ 3 := by
    rw [hJEq, ← pow_mul]
    exact hCostUpper.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hResJ : (S.depth5 : ℝ) ≤ J := by
    rw [hJEq]; exact hResUpper.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.Q_lower_bound.2.1
  have hCount (r : ℕ) (hr : r ≤ 40 * n * dual_core_variant A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQVPos : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.Q_lower_bound.1; omega))
      (by have := h.par.Q_lower_bound.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ hOneLeT4 hb).trans hLamLower, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    htLower2⟩
  ·
    rw [hRpowEq 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hLamLeTPowSucc (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJNonneg).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.hundred_le_lam.hLogLe46
    rw [Real.exp_neg]
    exact inv_anti₀ hJNonneg hle
  ·
    simpa using hCount 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQVPos
      _ ≤ U := hCount G.r G.r_le
  ·
    exact (spanning_rank_le_field_bound A.F Ω).trans h.par.degree.1
  ·
    rw [hRpowEq 12 (3 / 5) (by norm_num)]
    exact hCostUpper
  ·
    rw [IntervalDimensionModel.levelBounds3, hNumEq, hη, h.num.Db, h.num.η]
    positivity
  ·
    rw [IntervalDimensionModel.levelBounds3, hNumEq, hη, h.num.Db, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [IntervalDimensionModel.translateWitt, hη, h.num.η]
    have hCube2 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ hOneLeT4 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left ht20 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.depth5 : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.depth5 : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJNonneg (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : logRootDiscriminant A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hFieldTermNonneg2 : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.Q_lower_bound.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n
      · nlinarith
      · linarith
    have hJPow8 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hJ20 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hRpowEq 4 (1 / 5) (by norm_num)]
    exact hResLower
  ·
    rw [hRpowEq 5 (1 / 4) (by norm_num)]
    exact hResUpper

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

section

open NumberField

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

private theorem logRootDiscriminant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem count_factor_le_pow_mul {n Q V a b : ℕ} (hn : 0 < n) (hnLeQ2 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hnLeQ2 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem parameter_assembly_step : parameterAssemblyStep := by
  intro hProdWeight2 hSetupAux hSetupInt hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hBaseCondition2, hSetupSnd, -⟩, -⟩ := hProdWeight2 h
  obtain ⟨⟨hQ, hn, hnLeQ2, hV, htU⟩, ⟨-, hpU, -⟩, hCount, -, ⟨hH, hds, hJCond, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hCount G.r G.r_le
  have hUBound : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (count_factor_le_pow_mul hn hnLeQ2 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hUBound
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have hStepLe2 : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hBaseCondition2
  have hHundredLeU : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hBaseCondition2
  have hU4LeT : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ hStepLe2 (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ hStepLe2 (by norm_num)).trans hU4LeT
  have ht : (100 : ℝ) ≤ t := hHundredLeU.trans hUt
  have hK : 4 ≤ E.PrimeLifting.levelParameter2 n * 530 := by
    unfold E.PrimeLifting.levelParameter2
    omega
  have hT4LeJ : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hFNonneg : 0 ≤ degreeErrorConstant A.F := (logRootDiscriminant_nonneg2 A.F).trans hJCond
  have hFieldTermNonneg : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hVGe8 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJNonneg : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hT4LeJ
  have hVJNonneg : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hFieldTermNonneg, ?_, hds⟩, ⟨?_, hUBound⟩, hSetupInt h _ ?_, fun i hi => ?_⟩
  ·
    have hN5LeQ5 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnLeQ2) 5
    have hTwoQ5LeQ100 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ hOneLeQ (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have hOneLeQ5 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hOneLeQ
    have hX : 0 ≤ logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logApproximationScale A.F + degreeErrorConstant A.F + 2 * presentationLiftBound A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right hN5LeQ5 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right hTwoQ5LeQ100 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logApproximationScale A.F + degreeErrorConstant A.F + 2 * presentationLiftBound A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hSetupSnd
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold auxiliarySizes
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hRAddOneLeUReal : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hSetupSnd
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hEllILeEllR : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have hT2Nonneg : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) hT2Nonneg
    have hPoint4 : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) hT2Nonneg]
    have hCube2 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJBound : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hVGe8 hJNonneg
    have hWeightedNonneg : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hINonneg
    refine hInt (liftContext S V U J t) (hSetupAux h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => hSetupInt h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold auxiliarySizes
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

section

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
  have hEstimate12 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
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
  have hStepLe2 : 1 ≤ U := by linarith
  have hOneLeT4 : 1 ≤ t := (one_le_pow₀ hStepLe2).trans hUt
  have htPos : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hUPos2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ hStepLe2 (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have hExpEqPow2 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hUPos2.le hsq htPos (le_self_pow₀ hOneLeT4 (by norm_num))
  have hFourLeUPow : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ hStepLe2 (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hUPos2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hFourLeUPow (by positivity)
      _ = U ^ 60 := by ring
  have hEstimate12 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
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
  have hVJBound : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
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
  intro hSetup19 hAuxBound hProdWeight2 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZ
  dsimp only [liftContext, LiftParameters.h, LiftParameters.ε]
  obtain ⟨-, -, hExpLe26, ⟨hBaseCondition2, -, -⟩, -, -, -, -, -, -, -, -⟩ := hProdWeight2 hpre
  obtain ⟨hzt, -, hZLe6⟩ := (hAuxBound A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hQLower2, -, hnLeQ2, hVGe8, hUt⟩ := hpre.par.Q_lower_bound
  have hQPowLeU : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hBaseCondition2
  have hTenNLe2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hnLeQ2
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := hQPowLeU
  have hQLePow : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hHundredLeU : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have hStepLe2 : (1 : ℝ) ≤ U := by linarith
  have hTenNLeU : 10 * (n : ℝ) ≤ U := by exact_mod_cast hTenNLe2
  have hULeT : (U : ℝ) ≤ t := (le_self_pow₀ hStepLe2 (by norm_num)).trans hUt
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
  have hLamLowerBound : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.extendFiltration y₀, _, ⟨hBoxSupport, hBoxIntegral, hD'.trans ?_⟩, ?_⟩
  · rw [hLamLowerBound]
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
      have hPoint4 : S.point2 (fun _ _ => (1 : A.CoordPolynomial)) a P H = S₀.ζ' P.1 H a := by
        have hUnitMatrixEqOne : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.CoordPolynomial)) = 1 := by
          ext
          simp
        rw [IntervalDimensionModel.point2, hUnitMatrixEqOne, (S.cont P hP).spanningFamily.base H a hH.1, hpre.above.zeta]
      rw [LocalExpansionData.reduce_filtration_extension, hPoint4, hLamLowerBound]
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

end

end
