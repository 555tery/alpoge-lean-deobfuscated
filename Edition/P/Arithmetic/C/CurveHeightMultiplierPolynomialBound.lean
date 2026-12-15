/- Reading edition
Bounds the curve height multiplier by 15^40 u^40 whenever all parameters are at most u,
then deduces the bound (15aNd)^40.
-/

import P.Arithmetic.P.PlaneCurveHeightBoundPipeline

namespace ArithmeticCore.ControlledApproximation
open D E

private theorem height_threshold_le_of_le {a N d u : ℕ} (ha : a ≤ u) (hN : N ≤ u) (hd : d ≤ u) (hu : 1 ≤ u) :
    explicitHeightThreshold a N d ≤ 15 ^ 40 * u ^ 40 := by
  have P : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => Nat.pow_le_pow_right (by omega) h
  have O : ∀ k : ℕ, 1 ≤ u ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  have L : ∀ k : ℕ, k ≠ 0 → u ≤ u ^ k := fun k hk => Nat.le_self_pow hk u
  have hAN : a * N ≤ u ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hN
  have hu2 : u ≤ u ^ 2 := L 2 (by norm_num)
  have hR : degreeParameter2 a N d ≤ 24 * u ^ 4 :=
    calc degreeParameter2 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * u) ^ 2 * (3 * u ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (by linarith [O 2])
      _ = 24 * u ^ 4 := by ring
  have hQ : N * (a * (N - 1)) ≤ u ^ 3 :=
    calc N * (a * (N - 1)) ≤ u * (u * u) := Nat.mul_le_mul hN (Nat.mul_le_mul ha (by omega))
      _ = u ^ 3 := by ring
  have hMLe4 : degreeBoundFn a N d ≤ 2 * u ^ 3 :=
    calc degreeBoundFn a N d = d + N * (a * (N - 1)) := rfl
      _ ≤ 2 * u ^ 3 := by linarith [L 3 (by norm_num)]
  have hMBound4 : combinedDegreeBound a N d ≤ 15 * u ^ 5 :=
    calc combinedDegreeBound a N d = (a * N + 2) * (degreeBoundFn a N d + d + 2) := rfl
      _ ≤ (3 * u ^ 2) * (5 * u ^ 3) :=
        Nat.mul_le_mul (by linarith [O 2]) (by linarith [L 3 (by norm_num), O 3])
      _ = 15 * u ^ 5 := by ring
  have hMainBound2 : combinedBound2 degreeParameter2 a N d ≤ 426 * u ^ 9 :=
    calc combinedBound2 degreeParameter2 a N d
        = degreeParameter2 a N d * (1 + N + combinedDegreeBound a N d) + 1 + degreeBoundFn a N d + combinedDegreeBound a N d := rfl
      _ ≤ 24 * u ^ 4 * (17 * u ^ 5) + u ^ 9 + 2 * u ^ 9 + 15 * u ^ 9 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul hR (by linarith [O 5, L 5 (by norm_num)])) (O 9))
          (by linarith [P 3 9 (by norm_num)])) (by linarith [P 5 9 (by norm_num)])
      _ = 426 * u ^ 9 := by ring
  have hIP : cubicBound a N d ≤ 6400 * u ^ 6 :=
    calc cubicBound a N d = 100 * (a * N + d + 2) ^ 3 := rfl
      _ ≤ 100 * (4 * u ^ 2) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 6400 * u ^ 6 := by ring
  have hOneLe2 : combinedConst (combinedBound2 degreeParameter2) cubicBound a N d ≤ 2733226 * u ^ 15 :=
    calc combinedConst (combinedBound2 degreeParameter2) cubicBound a N d
        = combinedBound2 degreeParameter2 a N d +
          cubicBound a N d * (combinedBound2 degreeParameter2 a N d + 1) := rfl
      _ ≤ 426 * u ^ 15 + 6400 * u ^ 6 * (427 * u ^ 9) :=
        Nat.add_le_add (by linarith [P 9 15 (by norm_num)]) (Nat.mul_le_mul hIP (by linarith [O 9]))
      _ = 2733226 * u ^ 15 := by ring
  have hSBasic : resultantDegreeSum a N ≤ 2 * u ^ 3 :=
    calc resultantDegreeSum a N = N * (a * N - 1) + N * (a * (N - 1)) := rfl
      _ ≤ u * u ^ 2 + u ^ 3 := Nat.add_le_add (Nat.mul_le_mul hN (le_trans (Nat.sub_le _ _) hAN)) hQ
      _ = 2 * u ^ 3 := by ring
  have hRA : degreeParameter2 a N d * (a * N + N + a + 6) ≤ 216 * u ^ 6 :=
    calc degreeParameter2 a N d * (a * N + N + a + 6) ≤ 24 * u ^ 4 * (9 * u ^ 2) :=
        Nat.mul_le_mul hR (by linarith [O 2])
      _ = 216 * u ^ 6 := by ring
  have hLargeBound : resultantHeightConstant degreeParameter2 a N d ≤ 1338 * u ^ 10 :=
    calc resultantHeightConstant degreeParameter2 a N d = d * (2 * resultantDegreeSum a N + 2) *
          (degreeParameter2 a N d * (a * N + N + a + 6) + 2 * resultantDegreeSum a N + 3) := rfl
      _ ≤ u * (6 * u ^ 3) * (223 * u ^ 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith [O 3]))
          (by linarith [P 3 6 (by norm_num), O 6])
      _ = 1338 * u ^ 10 := by ring
  have hEval2 : differentialColumnCount a N ≤ 11 * u ^ 3 :=
    calc differentialColumnCount a N = (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + (3 * u) * (3 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 11 * u ^ 3 := by ring
  have hSC : syzygyColumnCount a N ≤ 4 * u ^ 3 :=
    calc syzygyColumnCount a N = (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1) := rfl
      _ ≤ u * (2 * u ^ 2) + u * (2 * u ^ 2) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by linarith [O 2]))
          (Nat.mul_le_mul (by omega) (by linarith [O 2]))
      _ = 4 * u ^ 3 := by ring
  have hIS : sexticBound a N ≤ 65536 * u ^ 14 :=
    calc sexticBound a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * u) ^ 6 * (2 * u ^ 2) ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by linarith [O 2]) _)
      _ = 65536 * u ^ 14 := by ring
  have hTripleProductBound : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * u ^ 3 :=
    calc (3 * N + 1) * (3 * a * N + 1) ≤ (4 * u) * (4 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 16 * u ^ 3 := by ring
  have hDoubleProductBound : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * u ^ 3 :=
    calc (2 * N + 1) * (2 * a * N + 1) ≤ (3 * u) * (3 * u ^ 2) :=
        Nat.mul_le_mul (by omega) (by linarith [O 2])
      _ = 9 * u ^ 3 := by ring
  have hCAux6 : quarticBound a N d ≤ 2622458 * u ^ 18 :=
    calc quarticBound a N d
        = d * ((3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N) *
            (sexticBound a N + (3 * N + 1) * (3 * a * N + 1) + differentialColumnCount a N + 3) +
          d * ((2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N) *
            (sexticBound a N + (2 * N + 1) * (2 * a * N + 1) + syzygyColumnCount a N + 3) := rfl
      _ ≤ u * (27 * u ^ 3) * (65566 * u ^ 14) + u * (13 * u ^ 3) * (65552 * u ^ 14) :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
          (Nat.mul_le_mul (Nat.mul_le_mul hd (by linarith))
            (by linarith [P 3 14 (by norm_num), O 14]))
      _ = 2622458 * u ^ 18 := by ring
  have hCLe : combinedHeightConstant (resultantHeightConstant degreeParameter2) quarticBound a N d ≤ 2623796 * u ^ 18 :=
    calc combinedHeightConstant (resultantHeightConstant degreeParameter2) quarticBound a N d
        = resultantHeightConstant degreeParameter2 a N d + quarticBound a N d := rfl
      _ ≤ 2623796 * u ^ 18 := by linarith [P 10 18 (by norm_num)]
  have hRatio : degreeParameter2 a N d * (N + 1) ≤ 48 * u ^ 5 :=
    calc degreeParameter2 a N d * (N + 1) ≤ 24 * u ^ 4 * (2 * u) := Nat.mul_le_mul hR (by omega)
      _ = 48 * u ^ 5 := by ring
  have hDBound5 : D.eliminationHeightConstant degreeParameter2 a N d ≤ 101 * u ^ 6 :=
    calc D.eliminationHeightConstant degreeParameter2 a N d
        = d * (1 + 4 * (N * (a * (N - 1))) + 2 * (degreeParameter2 a N d * (N + 1))) := rfl
      _ ≤ u * (101 * u ^ 5) :=
        Nat.mul_le_mul hd (by linarith [P 3 5 (by norm_num), O 5])
      _ = 101 * u ^ 6 := by ring
  have hNBound : degreeBound17 a N ≤ 26 * u ^ 5 :=
    calc degreeBound17 a N = 8 * a * N ^ 2 * (a * N + 2) + 2 * a * (N - 1) := rfl
      _ ≤ 8 * u * u ^ 2 * (3 * u ^ 2) + 2 * u * u :=
        Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hN _))
            (by linarith [O 2]))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (by omega))
      _ ≤ 26 * u ^ 5 := by linarith [P 2 5 (by norm_num)]
  calc explicitHeightThreshold a N d
      = (combinedConst (combinedBound2 degreeParameter2) cubicBound a N d + 1) *
          (combinedHeightConstant (resultantHeightConstant degreeParameter2) quarticBound a N d +
              D.eliminationHeightConstant degreeParameter2 a N d + 1) *
          (4 * degreeBound17 a N + 4) := rfl
    _ ≤ 2733227 * u ^ 15 * (2623898 * u ^ 18) * (108 * u ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by linarith [O 15]) (by linarith [P 6 18 (by norm_num), O 18]))
        (by linarith [O 5])
    _ = 2733227 * 2623898 * 108 * u ^ 38 := by ring
    _ ≤ 15 ^ 40 * u ^ 40 := Nat.mul_le_mul (by norm_num) (P 38 40 (by norm_num))

theorem height_threshold_bound : HeightThresholdBound := by
  intro a N d ha hN hd
  have ha' : a ≤ a * N * d :=
    calc a = a * 1 * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_left a (by omega)) hd
  have hN' : N ≤ a * N * d :=
    calc N = 1 * N * 1 := by ring
      _ ≤ a * N * d := Nat.mul_le_mul (Nat.mul_le_mul_right N ha) hd
  have hd' : d ≤ a * N * d :=
    calc d = 1 * 1 * d := by ring
      _ ≤ a * N * d := Nat.mul_le_mul_right d (Nat.mul_le_mul ha (by omega))
  calc explicitHeightThreshold a N d ≤ 15 ^ 40 * (a * N * d) ^ 40 := height_threshold_le_of_le ha' hN' hd' (by omega)
    _ = (15 * a * N * d) ^ 40 := by ring

end ArithmeticCore.ControlledApproximation
