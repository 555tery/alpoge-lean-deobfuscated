/- Reading edition
Bounds comparison constants and enlarged growth by powers of two, then converts the
instance size estimate into a double exponential cutoff bound.
-/

import P.PolynomialCriteria.E.ExplicitPrimeSelectionRadicalCutoffs

namespace ArithmeticCore.AbcCriteria
open E

section BasicProperties
variable {x y a b : ℕ}
private theorem mul_le_two_pow_add4 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_two_pow_mul6 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_two_pow_of_exponent_le2 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_two_pow_succ2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_two_pow_of_exponent_le2 h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow_succ (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_two_pow_succ2 h (b := 0) le_rfl (Nat.zero_le a)
end BasicProperties

theorem comparison_constant_le_two_pow {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : UniformDimensionBounds.importedComparisonConstant b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have b2 : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have hDoubleBound5 : 2 * b ≤ 2 ^ ε := le_two_pow_of_exponent_le2 b2 (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    le_two_pow_of_exponent_le2 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (show 100 ≤
        2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (succ_le_two_pow_succ (mul_le_two_pow_add4 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (show 10 ^ 4 ≤
          2 ^ 14 by norm_num) (pow_le_two_pow_mul6 (show b ≤ 2 ^ b by omega) 2))
        (pow_le_two_pow_mul6 b2 b)) hk))) (by omega)
  simp only [UniformDimensionBounds.importedComparisonConstant]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have hEpsRel : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := mul_le_two_pow_add4 (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (add_le_two_pow_succ2 h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact le_two_pow_of_exponent_le2 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (show 4 ≤ 2 ^ 2 by norm_num) hEpsRel)
        (add_le_two_pow_succ2 h₂ hDoubleBound5 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have hundred_le_lam : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine le_two_pow_of_exponent_le2 (pow_le_two_pow_mul6 (mul_le_two_pow_add4 (pow_le_two_pow_mul6 (show 3 ≤
        2 ^ 2 by norm_num) _) (pow_le_two_pow_mul6 hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at hundred_le_lam hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    le_two_pow_of_exponent_le2 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (mul_le_two_pow_add4
        (mul_le_two_pow_add4 (show 7 ≤ 2 ^ 3 by norm_num) hEpsRel) hH) (show b ≤ 2 ^ ε by omega))
      (pow_le_two_pow_mul6 hE 3)) (pow_le_two_pow_mul6 hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact le_two_pow_of_exponent_le2 (add_le_two_pow_succ2 (mul_le_two_pow_add4 (mul_le_two_pow_add4
      (mul_le_two_pow_add4 (mul_le_two_pow_add4 (mul_le_two_pow_add4 (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) hEpsRel) (pow_le_two_pow_mul6 hE 3)) hA) (pow_le_two_pow_mul6 hY (2 * b)))
        (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem scaled_preliminary_bound_le_cubic {n : ℕ} (hn : 65 ≤ n) : 200 * PreliminaryApproximation.combinedLiftExponent n ≤
    2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : PreliminaryApproximation.liftScaleExponent n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : hWMeasurable 2000 n ≤ n + 2000 := by unfold hWMeasurable; omega
    unfold PreliminaryApproximation.liftScaleExponent
    omega
  have hc : PreliminaryApproximation.liftExponentMultiplier n ≤ 233 *
      n := by unfold PreliminaryApproximation.liftExponentMultiplier; omega
  have h₁ : PreliminaryApproximation.liftScaleExponent n * PreliminaryApproximation.liftExponentMultiplier n ≤
      26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold PreliminaryApproximation.combinedLiftExponent
  omega

theorem enlarge_growth_add_two_le_two_pow {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : enlargeGrowth a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have upperUnit : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have hMulBound7 := pow_le_two_pow_mul6 hk 8
  simp only [enlargeGrowth, squareEnvelope, amplifiedGrowth, scaledGrowth, HasUniformCoordinateApproximation.poweredCubicBound]
  have hR : amplificationFactor ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      le_two_pow_of_exponent_le2 (add_le_two_pow_succ2 (mul_le_two_pow_add4 (show 2 ≤ 2 ^ 1 by norm_num)
          (mul_le_two_pow_add4 (show 1000 ≤ 2 ^ 10 by norm_num) hMulBound7))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact le_two_pow_of_exponent_le2 (pow_le_two_pow_mul6 h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize amplificationFactor ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have scaleK : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := comparison_constant_le_two_pow (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (le_two_pow_of_exponent_le2 (mul_le_two_pow_add4 (show 20 ≤ 2 ^ 5 by norm_num) (pow_le_two_pow_mul6 hR 4)) (by omega)) (by omega)
  generalize UniformDimensionBounds.importedComparisonConstant b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    le_two_pow_of_exponent_le2 (mul_le_two_pow_add4 (show 100 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow_mul6
        (mul_le_two_pow_add4 (mul_le_two_pow_add4 (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * PreliminaryApproximation.combinedLiftExponent n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    le_two_pow_of_exponent_le2 (pow_le_two_pow_mul6 hQ _) ((Nat.mul_le_mul_left _
        (scaled_preliminary_bound_le_cubic hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact le_two_pow_of_exponent_le2 (add_le_two_pow_succ2 (pow_le_two_pow_mul6 (mul_le_two_pow_add4
      (mul_le_two_pow_add4 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hMulBound7)
    (succ_le_two_pow_succ (mul_le_two_pow_add4 (succ_le_two_pow_succ hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem cutoff_reduction : SizeBoundToCutoff := by
  intro hS j hj
  have hk := hS j hj
  have hDepthLower5 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ depthExponent j by unfold depthExponent; omega))
  have hProductEstimate4 : depth j ^ 9 ≤ 2 ^ (depthExponent j * 9) := pow_le_two_pow_mul6 le_rfl 9
  have hSmallVal : (depth j + 1) ^ 9 ≤ 2 ^ (1 + depthExponent j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (mul_le_two_pow_add4 (show 2 ≤ 2 ^ 1 by norm_num) hProductEstimate4)
    omega
  have hEstimate3 : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact mul_le_two_pow_add4 (by norm_num) (pow_le_two_pow_mul6 le_rfl 4)
  have main := enlarge_growth_add_two_le_two_pow (a := 3 * rankParameter j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * rankParameter j + 5 ≤ 1803 * j by unfold rankParameter; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine le_two_pow_of_exponent_le2 main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact le_two_pow_of_exponent_le2 (b := 36 * j + 107) (mul_le_two_pow_add4 (le_refl (2 ^ 103))
      (mul_le_two_pow_add4 hEstimate3 hSmallVal)) (by unfold depthExponent; omega)

end ArithmeticCore.AbcCriteria
