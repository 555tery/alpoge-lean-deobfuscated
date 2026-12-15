/- Reading edition
Bounds sums, products and powers by successive iterates of an admissible growth function
to establish the degree one forward growth estimate.
-/

import P.Arithmetic.D.DegreeOneHeightReductionComponents

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.FourPointHypotheses

section BasicProperties
variable {M x y i j : ℕ}

private theorem add_le_pow_max_succ3 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add_of_le_pow3 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_mul_of_le (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end BasicProperties

section OrderedLevels
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le_growth_of_le_pow2 (hG : IsGrowthFunction a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hHundredLeSq : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hHundredLeSq)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : IsGrowthFunction a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_pow2 hG hE hx

private theorem monotone_growth_iterate (hG : IsGrowthFunction a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem growth_le_iterate_succ_of_le_iterate2 (hG : IsGrowthFunction a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_shifted_iterate_pow_one_of_le_iterate2 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_shifted_iterate {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_shifted_iterate_pow_one_of_le_param2 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem four_le_shifted_iterate_sq {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_shifted_iterate_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end OrderedLevels

theorem forward_step_growth_bound : degreeOneForwardGrowthBound := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : IsGrowthFunction a G := hS.1
  have mono := monotone_growth_iterate (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hKLeIterZero : k ≤ G^[0] s := hk
  have hSAddALeIterOne : s + a ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0) (le_shifted_iterate_pow_one_of_le_param2 le_rfl))
  have hSAddNKLeIterOne : s + n * k ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hKLeIterZero)))
  have hGSAddALeIterTwo : G (s + a) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hSAddALeIterOne
  have hGSAddNKLeIterTwo : G (s + n * k) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hSAddNKLeIterOne
  have hSAddALeIterTwo : s + a ≤ G^[2] s := hSAddALeIterOne.trans (mono (by norm_num))
  have hkLeIterTwo : k ≤ G^[2] s := hKLeIterZero.trans (mono (by norm_num))
  have hTwoLeBaseTwo : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hSAddALeIterTwo
  have hAuxPower := succ_le_shifted_iterate (a := a) hSAddALeIterTwo
  have hSeventhPowerBound := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hGSAddALeIterTwo
  have ta := mul_le_pow_add_of_le_pow3 hSeventhPowerBound (pow_le_pow_mul_of_le hAuxPower 2)
  have hNestedSumBound := add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo p1 ta) (mul_le_pow_add_of_le_pow3 pS hAuxPower)
  have hPairSumBound := add_le_pow_max_succ3 hTwoLeBaseTwo (mul_le_pow_add_of_le_pow3 hAuxPower hNestedSumBound) ta
  have hq3 : V.Vojta.TransferCertificate.DegreeOneTransferOfAuxiliaryBounds.univariateHeightBound G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo hPairSumBound pS)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hkLeIterTwo)))
  have hGAddSAddALeIterThree : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (le_shifted_iterate_pow_one_of_le_iterate2 hGSAddNKLeIterTwo) pS)
  have hNLeIterFour : N ≤ G^[4] s := hN.trans (growth_le_iterate_succ_of_le_iterate2 hG hq3)
  have hNestedGLeIterFour : G (G (s + n * k) + (s + a)) ≤ G^[4] s := growth_le_iterate_succ_of_le_iterate2 hG hGAddSAddALeIterThree
  have hSAddALeIterFour : s + a ≤ G^[4] s := hSAddALeIterOne.trans (mono (by norm_num))
  have hGSAddNKLeIterFour : G (s + n * k) ≤ G^[4] s := hGSAddNKLeIterTwo.trans (mono (by norm_num))
  have hsLeIterFour : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hCLeIterFour : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have hTwoLeBaseFour : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hAuxPower2 := succ_le_shifted_iterate (a := a) hSAddALeIterFour
  have hSeventhPowerBound2 := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hNLeIterFour
  have hLargeSumLeIterFive : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour
      (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hNestedGLeIterFour) hSeventhPowerBound2) (pow_le_pow_mul_of_le hAuxPower2 4)) (le_shifted_iterate_pow_one_of_le_iterate2 hGSAddNKLeIterFour))
      (mul_le_pow_add_of_le_pow3 eight_le_shifted_iterate_cube (pow_le_pow_mul_of_le hAuxPower2 2)))
  have hLinearSumLeIterFive : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hCLeIterFour)
      (four_le_shifted_iterate_sq (by norm_num))) (mul_le_pow_add_of_le_pow3 (add_le_pow_max_succ3 hTwoLeBaseFour
        (mul_le_pow_add_of_le_pow3 (four_le_shifted_iterate_sq (by norm_num)) hSeventhPowerBound2) r1) (le_shifted_iterate_pow_one_of_le_iterate2 hsLeIterFour))) r1)
  have hGLargeSumLeIterSix := growth_le_iterate_succ_of_le_iterate2 hG hLargeSumLeIterFive
  have hLinearSumLeIterSix : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hLinearSumLeIterFive.trans (mono (by norm_num))
  have h7 := le_iterate_succ_of_le_pow hG 6 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hGLargeSumLeIterSix) (le_shifted_iterate_pow_one_of_le_iterate2 hLinearSumLeIterSix))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end ArithmeticCore.UniformExplicitBoundsForm
