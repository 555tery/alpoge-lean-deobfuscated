/- Reading edition
Combines power-of-two estimates for the approximation parameters and enlarged growth
function to obtain an explicit bound depending on degree and precision.
-/

import P.ExplicitBounds.E.ExplicitRothBoundConclusion
import P.Arithmetic.E.ExplicitAbcAndPrimeSelection

namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues ArithmeticCore.PrimeBounds

section BasicProperties
variable {x y a b : ℕ}
private theorem mul_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_two_pow (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem raise_exponent (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem add_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := raise_exponent h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_two_pow h (b := 0) le_rfl
    (Nat.zero_le a)
end BasicProperties

private theorem le_two_pow_self (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem roth_selection_growth_le_two_pow {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (hDepthLeTwoPow : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : enlargeGrowth explicitGrowth 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [enlargeGrowth, AbcCriteria.squareEnvelope, amplifiedGrowth, scaledGrowth, AbcCriteria.amplificationFactor]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have hEighthPowerBound := pow_le_two_pow hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    raise_exponent (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num) (mul_le_two_pow (show 1000 ≤
        2 ^ 10 by norm_num) hEighthPowerBound))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : inputScale 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := raise_exponent (pow_le_two_pow hX _) (by omega)
  have hD : auxiliaryHeight 210 n (inputScale 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := mul_le_two_pow (show 210 ≤ 2 ^ 8 by norm_num) hDepthLeTwoPow
    have hd : logRadius (210 * n) ^ 2 ≤ 78 * P :=
      (logRadius_sq_le (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) hDepthLeTwoPow).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * logRadius (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := raise_exponent (b := 28890 * (P * n)) (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 128 ≤ 2 ^ 7 by
        norm_num)
      (pow_le_two_pow hDepthLeTwoPow 3)) (hd.trans (le_two_pow_self _))) (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact raise_exponent (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (pow_le_two_pow h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize auxiliaryHeight 210 n (inputScale 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := raise_exponent (b := 2 ^ 32 * W) (mul_le_two_pow (pow_le_two_pow (mul_le_two_pow (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_le_two_pow (mul_le_two_pow (succ_le_two_pow hR) (pow_le_two_pow hD 2)) 3)) 200) (pow_le_two_pow (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.PrimeLifting.growthParameter n * 530 ≤ 2 ^ 17 * n := by
    unfold E.PrimeLifting.growthParameter orderCutoff
    omega
  have hL : explicitGrowth n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    raise_exponent (pow_le_two_pow hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact raise_exponent (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 10 ^ 4 ≤
      2 ^ 14 by norm_num) hEighthPowerBound) (succ_le_two_pow (mul_le_two_pow
      (succ_le_two_pow hL) hR))) 2)
    (by omega)

theorem roth_aux_degree_le_two_pow {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (hDepthLeTwoPow : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : polynomialRothIndexBound n d (chernoffStepParameter t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : rothBaseParameter n d (chernoffStepParameter t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show rothBaseParameter n d (chernoffStepParameter t) = 384 * n * d * (d * (t +
        1)) by unfold rothBaseParameter chernoffStepParameter; ring).trans_le
      (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 384 ≤ 2 ^ 9 by norm_num) hDepthLeTwoPow) hd) hdt)
  have hFourDepthBound := mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) hDepthLeTwoPow
  have hE : polynomialCertificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d (chernoffStepParameter t)) ≤ 2 ^ (44 * (P * n)) :=
    raise_exponent (pow_le_two_pow (raise_exponent (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans
        (add_le_two_pow he hFourDepthBound (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : rothDegreeCorrection n d (chernoffStepParameter t) ≤ 2 ^ (44 * (P * n)) :=
    raise_exponent (mul_le_two_pow (mul_le_two_pow ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans hFourDepthBound))
        (succ_le_two_pow he)) (by omega)
  have h₁ := raise_exponent (b := 44 * (P * n)) hFourDepthBound (by omega)
  have h₂ := raise_exponent (b := 44 * (P * n)) he (by omega)
  have h₃ := raise_exponent (b := 44 * (P * n)) (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_two_pow (succ_le_two_pow hd)))
      (by omega)
  refine raise_exponent (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold polynomialRothIndexBound polynomialHTwoBound
  rw [pow_add]
  omega

theorem roth_bound_with_explicit_threshold :
    RothTypeApproximationWithConstant fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine binary_growth_to_approximation _ (binary_growth_of_prime_selection (J₀ := enlargeGrowth explicitGrowth 3 2) (Q :=
      enlargeGrowth explicitGrowth 3 2)
    (fun n d t hn _ => uniform_selection (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (binary_degree_bound_lower_bounds n d t).2.1 (by omega) (binary_degree_bound_lower_bounds n d t).1 (by
          have := (binary_degree_bound_lower_bounds n d t).2.1; omega))
    simple_binary_parameters_exist prime_selection_to_binary_growth balanced_to_general_growth) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, hLogParameterDef⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := raise_exponent hdt (by omega)
    have n₁ : 26 ≤ chernoffDimensionParameter d t := by unfold chernoffDimensionParameter; nlinarith
    have n₂ : chernoffDimensionParameter d t ≤ 12 * P * (t + 1) ^ 2 := by unfold chernoffDimensionParameter; nlinarith
    have hDepthLeTwoPow : chernoffDimensionParameter d t ≤ 2 ^ (5 * P) := raise_exponent (n₂.trans (mul_le_two_pow
        (mul_le_two_pow (show 12 ≤ 2 ^ 4 by
        norm_num) (le_two_pow_self P))
      (pow_le_two_pow (t₁.trans hdt) 2))) (by omega)
    have hk := roth_aux_degree_le_two_pow hP n₁ hDepthLeTwoPow (d₁.trans hdt) hdt
    have hB := roth_selection_growth_le_two_pow hP n₁ hDepthLeTwoPow hk
    have top : P ^ 2 * chernoffDimensionParameter d t ^ 2 * chernoffDimensionParameter d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * chernoffDimensionParameter d t ≤ P ^ 2 * chernoffDimensionParameter d t ^ 2 * chernoffDimensionParameter d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * chernoffDimensionParameter d t := by nlinarith
    have hDegreePlusFourLePow : d + 4 ≤ 2 ^ (P + 1) := add_le_two_pow (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← hLogParameterDef, mul_assoc]
    exact raise_exponent (mul_le_two_pow hDegreePlusFourLePow (add_le_two_pow (mul_le_two_pow (succ_le_two_pow
        (mul_le_two_pow (succ_le_two_pow (add_le_two_pow hB hB le_rfl)) (pow_le_two_pow
        (succ_le_two_pow hk) 2)))
      (pow_le_two_pow d₂ 2)) (mul_le_two_pow (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : univariateCoeffL1Norm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [univariateCoeffL1Norm]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end ArithBounds.RothTheorem2
