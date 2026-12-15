/- Reading edition
Derives frame value context bounds from Frobenius height estimates by expressing several
fractional powers of J as integer powers of its twentieth root.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination

namespace FrameValueContextBounds

private theorem rpow_one_div_twenty_pow2 {J : ℝ} (hIndexJ : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hIndexJ]
  congr 1
  ring

private theorem exists_twentieth_root_power_system {J : ℝ} (hIndexJ : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hIndexJ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [rpow_one_div_twenty_pow2 hIndexJ] <;> norm_num

end FrameValueContextBounds

set_option maxHeartbeats 400000 in
theorem frobenius_height_reduction : houseReduction := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hLe, hlt, -, ⟨hBaseCondition, -, hInnerSpec⟩, hProductBound, hDim, hKParam, hStepError, hcard, hSize, -, hnt⟩ := pb hP
  obtain ⟨hQLowerBound, hQConstraint, hQRelation, hQSize2, hUt⟩ := hP.par.Q_lower_bound
  obtain ⟨hc₀, hAboveBaseEq, hAboveParamEq, hAboveScaleEq, hκ, -, hAboveAuxEq, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, hParamSize⟩ := hP.par.size
  have hTwentyLeJ : (20 : ℝ) ≤ J := hP.hundred_le_lam.powerBound3
  have hJNonneg : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hVNeZero, hPosVal, hVAux, h5, hCoeffLe, hArith⟩ := FrameValueContextBounds.exists_twentieth_root_power_system hJNonneg
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hQLowerBound
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hQPos : (0 : ℝ) < Q := by linarith
  have hQPowHundredLeU : (Q : ℝ) ^ 100 ≤ U := by
    have hQPowLeU : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hBaseCondition
    exact_mod_cast hQPowLeU
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hOneLeQ (by norm_num)).trans hQPowHundredLeU)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hOneLeT : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have hTNonneg : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hOneLeQ hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hQPowHundredLeU 3
      _ ≤ t := hut 3 (by norm_num)
  rw [hVAux] at hlt
  have hLamNonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have hOneLeLam : (1 : ℝ) ≤ S.lam := (one_le_pow₀ hOneLeT).trans hLe
  have hTPowLeVSq : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ hOneLeT hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hLamLeVSq : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hLamNonneg (one_le_pow₀ hOneLeT)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := hTPowLeVSq 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ hTNonneg hVNeZero (by norm_num)).1 h2
  have hv1 : 1 ≤ v := hOneLeT.trans htv
  have hVPowMono : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have hTLeVSq : t ≤ v ^ 2 := by simpa using hTPowLeVSq 1 (by norm_num)
  have hVSqLeJ : v ^ 2 ≤ J := hPosVal ▸ hVPowMono (by norm_num)
  have htJ : t ≤ J := hTLeVSq.trans hVSqLeJ
  have hLamLeJ : (S.lam : ℝ) ≤ J := hLamLeVSq.trans hVSqLeJ
  have hQPowLeJ : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have hFloorVSqNonneg : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hOneLeUPowMulLam : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hOneLeLam
  have hRhoLeTwoUPowMulLam : ((liftContext S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hOneLeRho : 1 ≤ (liftContext S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hOneLeUPowMulLam)
  have hQPowMulRhoLeVSq : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) hLamNonneg
      _ ≤ v ^ 2 := hlt
  have hRLeU : (Ω.r : ℝ) ≤ U := by exact_mod_cast hInnerSpec
  obtain ⟨-, -, -, -, -, -, -, hAtZero, -⟩ := hf (0 : 𝓞 A.F) 0
  have hFieldTermNonneg : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
  have hFieldSizeNonneg : 0 ≤ logApproximationScale A.F := hP.par.size.2.1
  have hQMulLe2 : (Q : ℝ) * degreeErrorConstant A.F ≤ J :=
    calc (Q : ℝ) * degreeErrorConstant A.F ≤ (Q : ℝ) ^ 100 * degreeErrorConstant A.F := by
          gcongr; exact le_self_pow₀ hOneLeQ (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n) := by
          gcongr; linarith
      _ ≤ J := hParamSize
  have hLeJDivQ : degreeErrorConstant A.F ≤ J / Q := by
    rw [le_div_iff₀ hQPos, mul_comm]; exact hQMulLe2
  refine
    { Q_lower_bound := hQLowerBound
      bitsBound := hQConstraint
      scaled_linear_term_le_fourth_pow := hQRelation
      powerBound3 := hQPowLeJ 60 (by norm_num)
      logEventually := ?_
      ackermannBound2 := ?_
      tr := ?_
      sizeLogCost := ?_
      low := ?_
      levelBounds3 := ?_
      width_params_exist := ?_
      piBound2 := ?_
      xs2 := ?_
      joinShiftedUnit := ?_
      nodes := ?_
      hCardBound4 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ hOneLeT (by norm_num)).trans hLe)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hAboveScaleEq]
    obtain ⟨hLowerBound, hUpperBound, -, hFirstTerm⟩ := hP.num.ackermannBound2
    exact ⟨hLowerBound.trans hUpperBound, hFirstTerm⟩
  ·
    change S.translateWitt ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨hStepError.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((hQPowLeJ 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.sizeLogCost ≤ J / (Q : ℝ) ^ 60
    rw [hCoeffLe] at hProductBound
    rw [le_div_iff₀ (by positivity)]
    have hQPow60LeVPow8 : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.sizeLogCost * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hProductBound hQPow60LeVPow8 (by positivity) (by positivity)
      _ = J := by rw [hPosVal]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.depth5 ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.Db ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [hVAux]
    have hQPow200LeVSq : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans hTLeVSq
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hQPow200LeVSq hρ hFloorVSqNonneg (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.depth5 := h4.trans (h5 ▸ hSize)
      exact_mod_cast this
    · rw [hAboveAuxEq, hP.num.Db]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hPosVal ▸ hVPowMono (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hAboveScaleEq]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hLamLeVSq)
  ·
    change 0 ≤ S.levelBounds3 ∧ (Q : ℝ) ^ 20 * S.levelBounds3 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [hVAux, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := hQPowLeJ 21 (by norm_num)
    have hQPow20LeVSq : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans hTLeVSq
    refine ⟨hDim, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.levelBounds3 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have hJInvSqMulPowSix : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [hJInvSqMulPowSix]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hPosVal, ← pow_mul]; exact hVPowMono (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact hQPowLeJ 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.logP2 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hAboveParamEq, hP.num.logP2]
    refine ⟨Real.exp_pos _, ?_⟩
    have hRLeT : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have hTwoPowRLeExpT : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hQPow80LeExpT : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hLinearSubSqLeNeg : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) hTNonneg
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.logP2 ∧ t ^ 2 + S.logP2 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [hAboveParamEq, hP.num.logP2]
    refine ⟨one_le_pow₀ hOneLeT, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ hOneLeT two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (hTPowLeVSq 3 (by norm_num)).trans hVSqLeJ
    · have hThreeTSqLeJDivQPow : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (hTPowLeVSq 3 (by norm_num)).trans hVSqLeJ
      linarith
  ·
    intro P hPMem
    obtain ⟨p1, p2⟩ := hP.num.joinShiftedUnit P.1 (hP.above.mem P hPMem)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg hLamLeJ 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (liftContext S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      boxErrorTerm S.c₀ (Q ^ 122) (Q ^ 45 * (liftContext S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [hVAux, hArith]
    have hFloorVSqLeJ : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hVSqLeJ
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hFloorVSqLeJ⟩
    · apply Nat.le_floor
      push_cast
      exact hQPowMulRhoLeVSq
    · push_cast
      have hQPow122LeVPow15 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hPosVal]; ring
    · rw [hAboveBaseEq]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := hQPowLeJ 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold boxErrorTerm
      push_cast
      have hQPowMulRhoNonneg : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) = X at hQPowMulRhoNonneg hQPowMulRhoLeVSq ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hPosVal]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hVPowMono (by norm_num)
        _ = J ^ 2 := by rw [← hPosVal]; ring
  ·
    change Q ^ 45 * (liftContext S V U J t).ρ ≤ Q ^ 45 * (liftContext S V U J t).ρ ∧
      1 ≤ (liftContext S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (liftContext S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hOneLeRho, ?_, ?_⟩
    · rw [hArith]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hPosVal]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hVPowMono (by norm_num)
    · push_cast
      have hSixMulQPowPos : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hQPowMulUPowLeLam : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
            _ ≤ S.lam := hLe
        calc (Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change degreeErrorConstant A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, logHouse (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨hLeJDivQ.trans (div_le_self hJNonneg hOneLeQ), ?_, fun I => (Ω.le I).trans hLeJDivQ⟩
    rw [le_div_iff₀ hQPos]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hOneLeQ (by norm_num)).trans hQPowHundredLeU
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
