/- Reading edition
Combines bounds for powers, twentieth roots and quadratic expressions to derive auxiliary
parameter estimates from preliminary growth assumptions.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory

theorem rpow_twentieth_pow {J : ℝ} (hIndexJ : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hIndexJ]
  congr 1
  ring

theorem mul_pow_le_pow_of_lt_two_hundred {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (hSlotDegreeEq : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := hSlotDegreeEq
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem pow_le_pow_of_le_two_hundred {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (hSlotDegreeEq : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := hSlotDegreeEq
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem two_mul_le_sq_two_mul_of_le {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem neg_sq_le_twenty_mul_neg {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem eleven_mul_sub_sq_le_twenty_mul_neg {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem sq_add_eleven_mul_le_cube {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem two_lt_sq_of_twenty_le {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem parameter_estimates_of_growth_bounds : frameNumericsReduction := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨hLarge, hLamBound, hThirdBound, hFourthBound, hExp⟩ := pb S b C J t Q hP
  have hTwentyLeJ : (20 : ℝ) ≤ J := hP.hundred_le_lam.powerBound3
  have hJNonneg : 0 ≤ J := by linarith
  have hJPos : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [rpow_twentieth_pow hJNonneg]; norm_num
  have hRpowQuarter : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [rpow_twentieth_pow hJNonneg]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [rpow_twentieth_pow hJNonneg]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [rpow_twentieth_pow hJNonneg, ← Real.rpow_neg hJNonneg]; norm_num
  have hJTwentiethPowEq : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [rpow_twentieth_pow hJNonneg]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJNonneg _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hJNonneg _)
  have hResidualLe : (S.depth5 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.depth5]; exact Nat.floor_le (Real.rpow_nonneg hJNonneg _)
  rw [hu] at hρ hFourthBound hThirdBound
  rw [hRpowQuarter] at hResidualLe
  generalize J ^ (1 / 20 : ℝ) = w at hu hRpowQuarter hD hpi hJTwentiethPowEq hw0 hρ hResidualLe hFourthBound hThirdBound
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.Q_lower_bound
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hQPos : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.t_lower_bound
  have hTGeOne : 1 ≤ t := by linarith
  have hTNonneg : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.hundred_le_lam.twenty_le_b
  have hTFiftyLeWSq : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ hTGeOne (by omega)).trans hFourthBound
  have hSlotDegreeEq : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ hTGeOne (by norm_num)).trans hTFiftyLeWSq
    exact (pow_le_pow_iff_left₀ hTNonneg hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := hTGeOne.trans hSlotDegreeEq
  have hWPos : 0 < w := by linarith
  have hLamNonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamLeWSq : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right hLamNonneg (one_le_pow₀ hTGeOne)).trans hThirdBound
  have hQPowLeJ : (Q : ℝ) ^ 200 ≤ J := by
    rw [hJTwentiethPowEq]; exact pow_le_pow_of_le_two_hundred hOneLeQ le_rfl ht hSlotDegreeEq hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have hCZeroNonneg : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ hTNonneg hSlotDegreeEq 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [hJTwentiethPowEq]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have hJPowEq : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have hExpLe : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hExp 20
  refine
    { Q_lower_bound := hP.Q_lower_bound
      bitsBound := hP.bitsBound
      scaled_linear_term_le_fourth_pow := hP.scaled_linear_term_le_fourth_pow
      powerBound3 := ?_
      logEventually := ?_
      ackermannBound2 := ?_
      firstStandardForm := ?_
      tr := ?_
      sizeLogCost := ?_
      low := ?_
      levelBounds3 := ?_
      width_params_exist := ?_
      piBound2 := ?_
      xs2 := ?_
      sizes := ?_
      joinShiftedUnit := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hQPowLeJ
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hOneLeQ (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ hTGeOne (by norm_num)
      _ ≤ S.lam := hLamBound
  · obtain ⟨hAckFirst, hkAddTwo, -, hAckLast⟩ := hP.num.ackermannBound2
    exact ⟨hAckFirst, hkAddTwo, hAckLast⟩
  ·
    show 0 ≤ S.firstStandardForm ∧ S.firstStandardForm * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.firstStandardForm
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.scaled_linear_term_le_fourth_pow
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, two_mul_le_sq_two_mul_of_le hn hOneLeQ⟩
    have hTSqBound : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      mul_pow_le_pow_of_lt_two_hundred (by linarith) hOneLeQ (by norm_num) ht le_rfl hTGeOne (by norm_num)
    calc S.firstStandardForm * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left hTSqBound hLamNonneg
  ·
    show S.translateWitt ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have hQSixtyLeJSq : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hQPowLeJ).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold FrobeniusData.translateWitt
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        mul_pow_le_pow_of_lt_two_hundred (by linarith) hOneLeQ (by norm_num) ht hSlotDegreeEq hw1 (by norm_num)
      calc 8 * (S.depth5 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hJTwentiethPowEq, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) hQSixtyLeJSq
  ·
    show 2 * S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have hTBound : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      mul_pow_le_pow_of_lt_two_hundred (by linarith) hOneLeQ (by norm_num) ht le_rfl hTGeOne (by norm_num)
    calc 2 * S.c₀ * (S.depth5 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.depth5 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ hTNonneg hSlotDegreeEq 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hJTwentiethPowEq]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.depth5 ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.Db ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := pow_le_pow_of_le_two_hundred hOneLeQ (by norm_num) ht hSlotDegreeEq hw1 (by norm_num)
    have hQSixtyLeW : (Q : ℝ) ^ 60 ≤ w ^ 18 := pow_le_pow_of_le_two_hundred hOneLeQ (by norm_num) ht hSlotDegreeEq hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.depth5]
      apply Nat.le_floor
      push_cast
      rw [hRpowQuarter]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.Db]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [hJTwentiethPowEq]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ hLamLeWSq
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.levelBounds3 ∧ S.levelBounds3 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hDefEq : S.levelBounds3 = 4 * (J ^ 3 + S.c₀ * (S.depth5 : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold FrobeniusData.levelBounds3; rw [hP.num.Db, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [hDefEq]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg hCZeroNonneg (sq_nonneg _)))) (by positivity)
    · rw [hDefEq, div_le_iff₀ (by positivity), mul_comm (J ^ 6), hJPowEq]
      have hJLeCube : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.depth5 : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans hJLeCube
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, hJPowEq]
      have hQTwentyLeJSq : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hQPowLeJ).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have hPowLe60 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ hOneLeQ (by norm_num)).trans hQPowLeJ
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := two_lt_sq_of_twenty_le hTwentyLeJ
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.logP2 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have hQSixtyLeWPow : (Q : ℝ) ^ 60 ≤ w ^ 390 := pow_le_pow_of_le_two_hundred hOneLeQ (by norm_num) ht hSlotDegreeEq hw1 (by norm_num)
      have hWNeZero : w ≠ 0 := hWPos.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← hJTwentiethPowEq]; exact hExpLe
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos hJPos _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact neg_sq_le_twenty_mul_neg (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.logP2]
      exact eleven_mul_sub_sq_le_twenty_mul_neg hP.hundred_le_lam.t_lower_bound.2.1 hTNonneg
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.logP2 ∧ t ^ 2 + S.logP2 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ baseSize J t Q ∧ baseSize J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [hJTwentiethPowEq]
      exact (pow_le_pow_left₀ hTNonneg hSlotDegreeEq 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have hCubic : t ^ 2 + 11 * t ≤ t ^ 3 := sq_add_eleven_mul_le_cube hLarge
    refine ⟨sq_nonneg t, by rw [hP.num.logP2]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.logP2, le_div_iff₀ (by positivity)]
      have hPowLe60 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ hOneLeQ (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold baseSize
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        mul_pow_le_pow_of_lt_two_hundred (by linarith) hOneLeQ (by norm_num) ht le_rfl hTGeOne (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ hTGeOne (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → baseSize J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPMem
    obtain ⟨p1, p2⟩ := hP.num.joinShiftedUnit P hPMem
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hLamLeJ : (S.lam : ℝ) ≤ J := by
      rw [hJTwentiethPowEq]; exact hLamLeWSq.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg hLamLeJ 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.Q_lower_bound
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have hQPowLeT : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ hOneLeQ (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ hTGeOne (by omega)
        _ ≤ w ^ 2 := hFourthBound
    · push_cast
      rw [hD, hJTwentiethPowEq]
      have hQPowLeW : (Q : ℝ) ^ 122 ≤ w ^ 15 := pow_le_pow_of_le_two_hundred hOneLeQ (by norm_num) ht hSlotDegreeEq hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end ArithmeticCore.E.InfiniteDepthScaling
