/- Reading edition
Uses integer height estimates and positivity of the prescribed exponents to derive
logarithmic house bounds for auxiliary variables from integral size inequalities.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBounds
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

theorem integer_log_height_pow_le2 (x : ℤ) : ∀ n : ℕ, integerLogHeight (x ^ n) ≤ n * integerLogHeight x
  | 0 => by simp [integerLogHeight]
  | n + 1 => by
    rw [pow_succ]
    have h1 := logHeight_mul_le2 (x ^ n) x
    have h2 := integer_log_height_pow_le2 x n
    push_cast
    linarith

theorem integer_log_height_eq_log_abs2 (n : ℤ) (hn : n ≠ 0) : integerLogHeight n = Real.log |(n : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem one_le_ex2 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

set_option maxHeartbeats 1000000 in
theorem assignment_house_bounds_of_closure : AssignmentHouseBoundsReduction := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, quarterMin, hDistLe, presentationDegreeBound, hGcdAux, gcd, radius, ⟨hADeg, hALog, hAMonic⟩, ⟨hBDeg, hBLog, hBMonic⟩, ⟨hCDeg, hCLog, hCMonic⟩,
    ⟨hPrevDeg, hPrevLog, hPrevMonic⟩, ⟨hLastDeg, hLastLog, hLastMonic⟩, hLogBound44, hLogHouseLe7⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, hsb, hsc⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, logHouse (x * y) ≤ logHouse x + logHouse y := fun x y => (hL F x y).1
  have add_le_tower_succ2 : ∀ x y : 𝓞 F, logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 := fun x y => (hL F x y).2.1
  have activeKeys_neg : ∀ x : 𝓞 F, logHouse (-x) = logHouse x := fun x => (hL F x 0).2.2.1
  have hLogHouseNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => (hL F x 0).2.2.2.1
  have prime_dvd_degree : ∀ x y : 𝓞 F, y ≠ 0 → logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have hLogNormLe3 : ∀ x : 𝓞 F, x ≠ 0 → logNorm2 x ≤ (finrank ℚ F : ℝ) * logHouse x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, logHouse (n : 𝓞 F) = integerLogHeight n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, logHouse (x - y) ≤ max (logHouse x) (logHouse y) + 1 := fun x y => by
    have := add_le_tower_succ2 x (-y)
    rw [activeKeys_neg y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hOneLe : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 F
  have hTwoLeR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((cubicDegreeBound2 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold cubicDegreeBound2; push_cast; ring
  have hcF : ((auxParamThreshold (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((cubicDegreeBound2 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold auxParamThreshold; push_cast; ring
  set L : ℝ := onePlusLogAbsDiscriminant F with hPairNondeg
  set H : ℝ := StatementData.ht X with hIterAux3
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((cubicDegreeBound2 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have hFinrankNonneg : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have hLNonneg : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hOneLeRCube : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hRLePow4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hOneLeRCube hr0
      _ = r ^ 4 := by ring
  have hPowFourNonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hRankAddOneLeCube : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have hLinearLeBezout : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have hRankPowNonneg : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg hFinrankNonneg hPowFourNonneg
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right hRLePow4 hFinrankNonneg
  have tof : ∀ c : ℝ, c ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc hLNonneg
  have hLLeT : 1 * L ≤ T := tof 1 (by linarith)
  have hDegLe : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have hRLLeT : (r : ℝ) * L ≤ T := tof r (by linarith)
  have hRDLLeT : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hRankPowLe : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have hR4DLLeT : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hBezoutLe : (cubicDegreeBound2 (finrank ℚ F) : ℝ) * L ≤ T := tof (cubicDegreeBound2 (finrank ℚ F) : ℝ) (by linarith)
  have hDLeDL : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right hFinrankNonneg hOneLe
  have t1 : 1 ≤ T := by linarith
  have hRankLe4 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have hTNonneg : 0 ≤ T := by linarith
  have hHundredTLeH : 100 * T ≤ H := by
    have : 100 * T = ((auxParamThreshold (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have hRankTLe : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) hFinrankNonneg
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have hHLeDH : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have hTLeRankT : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left hTNonneg hd
  have hDSubOneNonneg : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have hRankHNonneg : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg hFinrankNonneg H0
  have hRankTNonneg : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg hFinrankNonneg hTNonneg
  have hla : logHouse R.a ≤ H + 6 * T := by linarith
  have hlc : logHouse R.c ≤ H + 6 * T := by linarith
  have hlb : logHouse (R.c - R.a) ≤ H + 6 * T := by linarith
  have hMZeroHeight2 : integerLogHeight R.M₀ ≤ 2 * T := by rw [integer_log_height_eq_log_abs2 _ hsc]; linarith
  have pow_mem_of_mem2 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → integerLogHeight (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := integer_log_height_pow_le2 s r
    rw [integer_log_height_eq_log_abs2 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have hHeightA : integerLogHeight (R.toRatSubalgebra ^ r) ≤ T := pow_mem_of_mem2 _ hsa hPrevDeg
  have hHeightB : integerLogHeight (R.hbStep ^ r) ≤ T := pow_mem_of_mem2 _ hsb hLastDeg
  have hIntLogHeight : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → integerLogHeight s ≤ T := fun s hs h1 => by
    rw [integer_log_height_eq_log_abs2 _ hs]; linarith
  have hHeightNa : integerLogHeight R.hInPolar ≤ T := hIntLogHeight _ hna hADeg
  have hHeightNb : integerLogHeight R.nb ≤ T := hIntLogHeight _ hnb hBDeg
  have hHeightNc : integerLogHeight R.hNormHeight2 ≤ T := hIntLogHeight _ hnc hCDeg
  have pm := logHeight_mul_le2
  have hMOneHeight : integerLogHeight R.M₁ ≤ 5 * T := by
    unfold AuxiliaryArithmeticData.M₁
    have := pm (R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar * R.nb) R.hNormHeight2
    have := pm (R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar) R.nb
    have := pm (R.toRatSubalgebra ^ r * R.hbStep ^ r) R.hInPolar
    have := pm (R.toRatSubalgebra ^ r) (R.hbStep ^ r)
    linarith
  have hMuHeight : integerLogHeight R.μ ≤ 7 * T := by
    unfold AuxiliaryArithmeticData.μ; have := pm R.M₀ R.M₁; linarith
  have hIntCastNe : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have hARelation : (R.hInPolar : 𝓞 F) * R.a = R.U * R.a₂ := R.hARelation
  have hIdentity5 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.hIdentity5
  have hCRelation : (R.hNormHeight2 : 𝓞 F) * R.c = R.W * R.c₂ := R.hCRelation
  have hBezout3 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.hBezout3
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (hIntCastNe _ hna) ha (by rw [hARelation, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (hIntCastNe _ hnb) hb (by rw [hIdentity5, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (hIntCastNe _ hnc) hc0 (by rw [hCRelation, h0, zero_mul])
  have hUHouse : logHouse R.U ≤ H + 7 * T := by
    have : logHouse R.U ≤ logHouse R.a + (r : ℝ) ^ 4 * L := hALog (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hVHouse : logHouse R.V ≤ H + 7 * T := by
    have : logHouse R.V ≤ logHouse (R.c - R.a) + (r : ℝ) ^ 4 * L := hBLog (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hWHouse : logHouse R.W ≤ H + 7 * T := by
    have : logHouse R.W ≤ logHouse R.c + (r : ℝ) ^ 4 * L := hCLog (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hAuxBound : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHouse (∏ j, u j ^ k j) ≤ logHouse y + (r : ℝ) ^ 4 * L) →
      logHouse y ≤ H + 6 * T → logHouse (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have hAuxBound2 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHouse (∏ j, u j ^ k j) ≤ logHouse y + (r : ℝ) ^ 4 * L) →
      logHouse y ≤ H + 6 * T → ∀ j, logHouse (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact one_le_ex2 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have hAZetaBound : logHouse (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm2 R.a / (finrank ℚ F : ℝ) ≤ logHouse R.a := by
      rw [div_le_iff₀ (by linarith)]; have := hLogNormLe3 R.a ha; linarith
    linarith
  have hBXiBound : logHouse ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm2 (R.c - R.a) / (finrank ℚ F : ℝ) ≤ logHouse (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := hLogNormLe3 _ hb; linarith
    linarith
  have hDivBound : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) hTwoLeR
    linarith
  have hFirstRootBound : logHouse (auxVarValues R AuxVar2.unitA) ≤ H / r + 4 * T := by
    show logHouse R.α ≤ _
    have h1 : logHouse R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := hDivBound (6 * T) (by linarith)
    linarith
  have hSecondRootBound : logHouse (auxVarValues R AuxVar2.unitB) ≤ H / r + 4 * T := by
    show logHouse R.β ≤ _
    have h1 : logHouse (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := hDivBound (6 * T) (by linarith)
    linarith
  have eq_zero_of_rat_smul_mem_lattice : logHouse (auxVarValues R AuxVar2.prodA) ≤ H + 18 * T := by
    have e : auxVarValues R AuxVar2.prodA = ((R.μ * (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hInPolar) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold AuxiliaryArithmeticData.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.hbStep : 𝓞 F) ^ r * R.nb * R.hNormHeight2)) * hARelation
    rw [e]
    have h1 := lmul ((R.μ * (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hInPolar) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.hbStep ^ r * R.nb * R.hNormHeight2 * R.hInPolar)
    have := pm (R.hbStep ^ r * R.nb * R.hNormHeight2) R.hInPolar
    have := pm (R.hbStep ^ r * R.nb) R.hNormHeight2
    have := pm (R.hbStep ^ r) R.nb
    linarith
  have conj_tensorPow_mem : logHouse (auxVarValues R AuxVar2.base_specialization) ≤ H + 18 * T := by
    have e : auxVarValues R AuxVar2.base_specialization = ((R.μ * (R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2 * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold AuxiliaryArithmeticData.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.toRatSubalgebra : 𝓞 F) ^ r * R.hInPolar * R.hNormHeight2)) * hIdentity5
    rw [e]
    have h1 := lmul ((R.μ * (R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2 * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2 * R.nb)
    have := pm (R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2) R.nb
    have := pm (R.toRatSubalgebra ^ r * R.hInPolar) R.hNormHeight2
    have := pm (R.toRatSubalgebra ^ r) R.hInPolar
    linarith
  have hScaledHeight2 : ∀ y : 𝓞 F, logHouse y ≤ H + 6 * T → logHouse ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have hAHouse : logHouse (auxVarValues R AuxVar2.a) ≤ H + 18 * T := hScaledHeight2 _ hla
  have hBHouse : logHouse (auxVarValues R AuxVar2.b) ≤ H + 18 * T := hScaledHeight2 _ hlb
  have hCHouse : logHouse (auxVarValues R AuxVar2.c) ≤ H + 18 * T := hScaledHeight2 _ hlc
  have lm : logHouse (auxVarValues R AuxVar2.m) ≤ 14 * T := by
    show logHouse ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have hZetaA2House : logHouse (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.hInPolar : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * hARelation
    have h1 := prime_dvd_degree (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.hInPolar : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hUHouse hDSubOneNonneg
    linarith
  have hXiB2House : logHouse (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * hIdentity5
    have h1 := prime_dvd_degree (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hVHouse hDSubOneNonneg
    linarith
  have hCTwoBound2 : logHouse R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.hNormHeight2 : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * hCRelation
    have h1 := prime_dvd_degree R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.hNormHeight2 : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hWHouse hDSubOneNonneg
    linarith
  have hA1House : logHouse R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.hbStep ^ r * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold AuxiliaryArithmeticData.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.hbStep ^ r * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.hbStep ^ r * R.nb) R.hNormHeight2
    have := pm (R.hbStep ^ r) R.nb
    linarith
  have lb1 : logHouse R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold AuxiliaryArithmeticData.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.toRatSubalgebra ^ r * R.hInPolar * R.hNormHeight2 : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.toRatSubalgebra ^ r * R.hInPolar) R.hNormHeight2
    have := pm (R.toRatSubalgebra ^ r) R.hInPolar
    linarith
  have reduce_sum_smul : logHouse R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold AuxiliaryArithmeticData.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.toRatSubalgebra ^ r * R.hbStep ^ r * R.hInPolar) R.nb
    have := pm (R.toRatSubalgebra ^ r * R.hbStep ^ r) R.hInPolar
    have := pm (R.toRatSubalgebra ^ r) (R.hbStep ^ r)
    linarith
  have hSZeroBound3 : logHouse R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc hFinrankNonneg
    linarith only [hLogHouseLe7, h1, hBezoutLe, hTLeRankT]
  have hT0House : logHouse R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination hBezout3
    have h1 := prime_dvd_degree R.t₀ R.c hc0
    rw [e] at h1
    have h2 := add_le_tower_succ2 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, activeKeys_neg] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (integerLogHeight R.M₀) (logHouse (R.s₀ * R.a)) ≤ integerLogHeight R.M₀ + logHouse (R.s₀ * R.a) :=
      max_le (by linarith [hLogHouseNonneg (R.s₀ * R.a)]) (by linarith [integerLogHeight_nonneg R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc hDSubOneNonneg
    linarith
  have hSTSumHouse : logHouse (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := add_le_tower_succ2 R.s₀ R.t₀
    have h2 : max (logHouse R.s₀) (logHouse R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) hT0House
    linarith
  have hAuxHeight2 : logHouse (auxVarValues R AuxVar2.energy) ≤ 3 * H + 21 * T := by
    show logHouse R.φ ≤ _
    unfold AuxiliaryArithmeticData.φ
    have h1 := hAuxBound R.hANorm2 R.a hALog hla
    have h2 := hAuxBound R.ub (R.c - R.a) hBLog hlb
    have h3 := hAuxBound R.hCNorm2 R.c hCLog hlc
    have := lmul ((∏ j, R.hANorm2 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.hCNorm2 j ^ (ex r j - 1))
    have := lmul (∏ j, R.hANorm2 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have hQ0House : logHouse (auxVarValues R (AuxVar2.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show logHouse (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have hQOneBound3 : logHouse (auxVarValues R (AuxVar2.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show logHouse ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have hQTwoBound4 : logHouse (auxVarValues R (AuxVar2.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show logHouse (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (logHouse (R.t₀ * R.b₁ * R.a₁)) (logHouse ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have hLogUa := hAuxBound2 R.hANorm2 R.a hALog hla
  have lub := hAuxBound2 R.ub (R.c - R.a) hBLog hlb
  have hLogUc := hAuxBound2 R.hCNorm2 R.c hCLog hlc
  have hHDivLe : H / r ≤ H := div_le_self H0 (by linarith)
  have hScaleEq15 : ((auxParamThreshold (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans hFirstRootBound (by linarith)
      · exact le_trans hSecondRootBound (by linarith)
      · exact le_trans eq_zero_of_rat_smul_mem_lattice (by linarith)
      · exact le_trans conj_tensorPow_mem (by linarith)
      · exact le_trans hAHouse (by linarith)
      · exact le_trans hBHouse (by linarith)
      · exact le_trans hCHouse (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (hT0House : logHouse (auxVarValues R AuxVar2.s) ≤ _) (by linarith)
      · exact le_trans (hSTSumHouse : logHouse (auxVarValues R AuxVar2.t) ≤ _) (by linarith)
      · exact le_trans hAuxHeight2 (by linarith)
    · fin_cases i
      · exact le_trans hQ0House (by linarith)
      · exact le_trans hQOneBound3 (by linarith)
      · exact le_trans hQTwoBound4 (by linarith)
    · fin_cases v
      · exact le_trans (hLogUa j : logHouse (auxVarValues R (AuxVar2.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : logHouse (auxVarValues R (AuxVar2.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (hLogUc j : logHouse (auxVarValues R (AuxVar2.u 2 j)) ≤ _) (by linarith)
  · rw [hScaleEq15]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [hScaleEq15]; linarith
  · rw [hScaleEq15]; linarith
  · rw [hScaleEq15]; linarith

end ArithmeticCore.F
