/- Reading edition
Combines derivative bounds, cofactor estimates and dyadic counting for integer points near
the curve u = a·v^{2/3} into an explicit count of order N^{10/11}.
-/

module
public import P.Arithmetic.C.CuspRegionPointEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
open MvPolynomial
open scoped Polynomial

theorem cusp_region_count_le_ten_elevenths_pow {f H G : BinaryPolynomial2} {cs :
    ℚ} {C0 hTwoLeC a κ c1 e1 hEvalSingle netParams approxPoint N B : ℝ}
    (hCNonneg : 1 ≤ C0) (hκ : 0 < κ) (hKappaAtA : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (hCTwoLe : 0 ≤ hTwoLeC)
    (hcs : cs ≠ 0) (hWeightLeFour : 0 < netParams) (hEpsLeHalfA : hEvalSingle ≤ a / 2) (hEpsLeInv : hEvalSingle ≤ 1 / (2 * (a + κ)))
    (hEpsLeHalf : hEvalSingle ≤ 1 / 2)
    (hCBound : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (hT1 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (hUpperBound : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (hChain10 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ hTwoLeC * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, approxPoint ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ netParams * Y ^ (1 / 6 : ℝ)) →
      (∀ i, hEvalSingle * Y ≤ (z i).1 ∧ hEvalSingle * (z i).1 ≤ Y ∧ hEvalSingle * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        hEvalSingle * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ hTwoLeC * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max approxPoint 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / netParams + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set GenericFilterBasicFacts := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set yThreshold := max (max approxPoint 1) (GenericFilterBasicFacts ^ 8) with hThresholdDef2
  set isPrimrecApproximation := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with hKLeL
  set ValuedField := hTwoLeC * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hNBound : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with hYDef
  have hYBound : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have hYNonneg : 0 < Y := by linarith
  have hBDef2 : B = Y ^ (3 / 2 : ℝ) := by rw [hYDef, ← Real.rpow_mul hB0]; norm_num
  have hYBound3 : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value GenericFilterBasicFacts yThreshold isPrimrecApproximation ValuedField Y
  have hPoint4 : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    cusp_region_coordinate_bounds hκ hKappaAtA hYBound (hT z hz).1.1 (by rw [← hBDef2]; exact (hT z hz).2.2.2.1)
      (by rw [← hBDef2]; exact (hT z hz).2.2.2.2)
  have hMBound : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply card_pos_int_finset_le _ _ hMBound
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := hPoint4 z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have hAtZero : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have hFiberSum : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      hTwoLeC * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    fiber_card_le_of_second_derivative hκ hKappaAtA he1 hB hNBound hChain10 hUpperBound T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have hDegree := card_le_image_fst_mul_fiber_bound T _ hFiberSum
  have hKfNonneg : 0 ≤ ValuedField := by rw [hKf]; positivity
  have hFactorNonneg9 : 0 ≤ isPrimrecApproximation := by rw [hKLeL]; positivity
  have hpBound : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hThresholdOne : 1 ≤ yThreshold := by rw [hThresholdDef2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / netParams + 1) * (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have hTraceZero : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hYNonneg.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hNBound]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have hSqrtNLe : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ hYBound3 hB0
    rw [hsq] at hDegree
    calc (T.card : ℝ) ≤ _ := hDegree
      _ ≤ (2 * (a + κ) * Y) * (hTwoLeC * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * hTwoLeC * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * hTwoLeC *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * ValuedField * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hThresholdOne (by positivity : 0 ≤ 2 * (a + κ) * ValuedField),
            mul_nonneg hKfNonneg hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hYBound (by norm_num)
      rw [← hBDef2] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hKfBound : hTwoLeC * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ ValuedField := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) hCTwoLe
    have hCardAux9 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * ValuedField :=
      hDegree.trans (mul_le_mul_of_nonneg_left hKfBound (Nat.cast_nonneg _))
    by_cases hPowLe : yThreshold ≤ Y
    · rcases T.eq_empty_or_nonempty with hETBound | ⟨z0, hZero⟩
      · rw [hETBound, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * yThreshold := mul_nonneg (by positivity) (by linarith only [hThresholdOne])
        exact mul_nonneg (mul_nonneg hKfNonneg (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 hZero
      have hlb := val_lower_bound_in_cusp_region hκ hKappaAtA hc1 hCBound hT1 z0 hz.1.1 hz.1.2 hz.2.1
      rw [← hKLeL] at hlb
      have hYLowerPowerLe : Y ^ (19 / 20 : ℝ) ≤ isPrimrecApproximation / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [hYDef, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 hFactorNonneg9
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have hYFiveSixthsLe : Y ^ (5 / 6 : ℝ) ≤ (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hYBound (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hYNonneg.le]; norm_num
          _ ≤ (isPrimrecApproximation / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hYLowerPowerLe (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) hNBound
      have hLiftBoundLeY : approxPoint ≤ Y := by
        have : approxPoint ≤ yThreshold := by rw [hThresholdDef2]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hPowEightLeY : GenericFilterBasicFacts ^ 8 ≤ Y := by
        have : GenericFilterBasicFacts ^ 8 ≤ yThreshold := by rw [hThresholdDef2]; exact le_max_right _ _
        linarith
      have hWp : 0 < netParams * Y ^ (1 / 6 : ℝ) := by positivity
      have hProduct3 : ∀ z ∈ T, hEvalSingle * Y ≤ z.1 ∧ hEvalSingle * z.1 ≤ Y ∧ hEvalSingle * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          hEvalSingle * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := hPoint4 z hz
        have hv1 := (hT z hz).2.2.2.1
        have hVSpec3 := (hT z hz).2.2.2.2
        rw [← hBDef2]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have hNz2 : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalfA hYNonneg.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right hEpsLeInv hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalf hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalf hNz2, hVSpec3]
      have hUAux11 := card_first_coords_le_of_triple_rule T
        (fun z => hEvalSingle * Y ≤ z.1 ∧ hEvalSingle * z.1 ≤ Y ∧
          hEvalSingle * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ hEvalSingle * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (netParams * Y ^ (1 / 6 : ℝ)) hWp hMBound
        (fun z hz => ⟨le_trans (by positivity) (hPoint4 z hz).1, (hPoint4 z hz).2⟩)
        (fun z hz => ⟨hProduct3 z hz, not_lt.2 (cofactor_val_le_rpow hcs hCNonneg hκ hKappaAtA hYBound hfv hCBound z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← hBDef2]; exact (hT z hz).2.2.2.1)
          (by rw [← hBDef2]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact hPowEightLeY))⟩)
        (hW Y hLiftBoundLeY)
      have hScaleAux28 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add hYNonneg]; norm_num
      have hDivEq2 : 2 * (a + κ) * Y / (netParams * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / netParams * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [hScaleAux28]
          _ = _ := by field_simp
      have hFiveLeSix : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow hYBound (by norm_num)
      rw [hDivEq2] at hUAux11
      have hCount2 : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / netParams + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [hUAux11, hFiveLeSix]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * ValuedField := hCardAux9
        _ ≤ (2 * (2 * (a + κ) / netParams + 1) * Y ^ (5 / 6 : ℝ)) * ValuedField := by gcongr
        _ ≤ (2 * (2 * (a + κ) / netParams + 1) *
            ((isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * ValuedField := by
            gcongr
        _ = ValuedField * (2 * (2 * (a + κ) / netParams + 1) * (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg hKfNonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [hThresholdOne] : (0 : ℝ) ≤ yThreshold))]
    · rw [not_le] at hPowLe
      have h1 : 2 * (a + κ) * yThreshold * ValuedField ≤
          ValuedField * (2 * (a + κ) * yThreshold + 2 * (2 * (a + κ) / netParams + 1) * (isPrimrecApproximation /
              e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg hKfNonneg hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * ValuedField := hCardAux9
        _ ≤ 2 * (a + κ) * Y * ValuedField := by gcongr
        _ ≤ 2 * (a + κ) * yThreshold * ValuedField := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) hpBound)

end ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
