/- Reading edition
Proves elementary power bounds, real inequalities comparing selected weighted sums against
thresholds, and assembles them into a statement selecting stage coefficients satisfying
required weight conditions.
-/

import P.Arithmetic.C.ConstantTupleReductionStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2


theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem hundred_cube_le_constantSize (k : ℕ) : 100 * k ^ 3 ≤ importedConstantSizeC k := by
  have h1 : k ^ 3 ≤ 2 ^ (k * 3) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (lt_two_pow k).le 3
  have hPowAddFour : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  have h2 : k * 3 + 7 ≤ 2 ^ (k + 4) := by
    have := lt_two_pow k
    rw [hPowAddFour]; omega
  have h3 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := (lt_two_pow _).le
  have h5 : 2 ^ (k * 3 + 7) ≤ importedConstantSizeC k := by
    unfold importedConstantSizeC; exact Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
  calc 100 * k ^ 3 ≤ 2 ^ 7 * 2 ^ (k * 3) := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (k * 3 + 7) := by rw [← pow_add, add_comm]
    _ ≤ importedConstantSizeC k := h5

theorem growth_scale_step_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < growthScale k s j ∧ 0 ≤ growthScale k s (j - 1) ∧ growthScale k s (j - 1) ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ errorThreshold2 k s ∧ errorThreshold2 k s ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * quadraticFactor k) := by
    unfold quadraticFactor; apply one_div_pos.mpr; nlinarith
  have hr : hEvalAux7 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold hEvalAux7; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : growthScale k s j = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold growthScale; rw [if_neg (by omega), hr]
  have hc1 : growthScale k s 1 = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold growthScale; rw [if_neg (by omega), hr]
  have hcpos : 0 < growthScale k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hOffsetPos : 0 < growthScale k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hOffsetStep : 0 ≤ growthScale k s (j - 1) ∧ growthScale k s (j - 1) ≤ growthScale k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : growthScale k s (j - 1) = 1 / (4 * quadraticFactor k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold growthScale; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : growthScale k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold growthScale; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have hRateLe3 : errorThreshold2 k s = growthScale k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold errorThreshold2; rw [← hr]; ring
  have hOffsetMono : growthScale k s 1 ≤ growthScale k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hOffsetStep.1, hOffsetStep.2, ?_, ?_⟩
  · rw [hRateLe3]; exact div_nonneg (mul_nonneg hOffsetPos.le hr0.le) (by norm_num)
  · rw [hRateLe3]
    have := mul_le_mul_of_nonneg_right hOffsetMono hr0.le
    linarith

theorem weighted_threshold_add_errors_le (K R w c e c1 exceptionRateNNReal mu ga gaBound S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hCoeffNonneg5 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hMarginNonneg : 0 ≤ exceptionRateNNReal) (hRateLe3 : exceptionRateNNReal ≤ w / 20) (hMuLe7 : mu ≤ (1 + 2 * K) * exceptionRateNNReal) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hCeilLe11 : gaBound ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * exceptionRateNNReal) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * exceptionRateNNReal ≤ S) :
    c * gaBound + mu + exceptionRateNNReal + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have hOneLeCube : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hSizePos2 : 0 < R := by linarith
  have hInvRNonneg : 0 ≤ 1 / R := one_div_nonneg.mpr hSizePos2.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hInvRNonneg
    have hRMulInv : R * (1 / R) = 1 := mul_one_div_cancel hSizePos2.ne'
    linarith
  have hKwNonneg : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hKCubeMulWNonneg : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hKwMulFLe := mul_le_mul_of_nonneg_left hF hKwNonneg
  have hKCubeWMulFLe := mul_le_mul_of_nonneg_left hF hKCubeMulWNonneg
  have hKFourthWCancel : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have hCoeffMulInvKLe : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hCoeffNonneg5 hu1
  have hRateMulInvKLe : exceptionRateNNReal * (1 / K) ≤ exceptionRateNNReal := mul_le_of_le_one_right hMarginNonneg hu1
  have hCoeffScaleNonneg : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hCoeffNonneg5 (mul_nonneg (by positivity) hInvRNonneg)
  have hRateScaleNonneg : 0 ≤ exceptionRateNNReal * (K ^ 2 * (1 / R)) := mul_nonneg hMarginNonneg (mul_nonneg (by positivity) hInvRNonneg)
  have hCoeffGaBound : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have hRateGaBound : exceptionRateNNReal * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul hRateLe3 hga hGaNonneg (by linarith)
  have hKRateBound : K * exceptionRateNNReal ≤ K * (w / 20) := mul_le_mul_of_nonneg_left hRateLe3 hK0.le
  have hRateLeKRate : exceptionRateNNReal ≤ K * exceptionRateNNReal := le_mul_of_one_le_left hMarginNonneg hK
  have hScaledErrorBound : 12 * K ^ 4 * w * gaBound ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hCeilLe11 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have hKSqLeCube : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right hKSqLeCube hw
  have hKwLeKCubeW : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans hKSqLeCube) hw
  have hWLeKCubeW : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw hOneLeCube
  linarith

theorem weighted_sum_max_zero_le {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have hValLe7 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hGNonneg : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hGNonneg
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hKMulKcNonneg := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => hValLe7 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem le_weighted_sum_max_zero {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hSizePos2 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hKMulInvRNonneg : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hSizePos2.le)
  have hSumDLeQuarter : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have hValLe7 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hKMulInvRNonneg
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum hValLe7
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hKMulInvRNonneg)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hKMulInvRNonneg
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hWeightedGLower : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hSumLeMax : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hWeightedSumEq : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hWeightedGLower ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hSumDLeQuarter (by linarith)
  linarith

theorem weight_selection_statement_holds : ExistsAdmissibleRuleParameters := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ hg2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hOneLeCube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (importedConstantSizeC k : ℝ) := by exact_mod_cast hundred_cube_le_constantSize k
  have hSizePos2 : (0 : ℝ) < importedConstantSizeC k := by linarith
  have hCardPhiLeK : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : hEvalAux7 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ hEvalAux7 k := by rw [heC]; positivity
  have hInvLeTwelfth : hEvalAux7 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hInvDivLe : hEvalAux7 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hInvLeTwelfth
  have hInvDivNonneg : 0 ≤ hEvalAux7 k / k := div_nonneg he0 hK0.le
  have hWeightedGBound : ∀ j, j < s → ∑ f, (g j f : ℝ) * hg2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * hg2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hCardPhiLeK (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hGammaBound : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hWeightedGBound j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hCeilLt : ∀ l, ⌈(τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ)⌉₊ < importedConstantSizeC k := by
    intro l
    have hy0 : 0 ≤ (τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hSizePos2.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ) ≤ (1 / 4 + 1 / 12) * (importedConstantSizeC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hSizePos2.le
    have h3 : (⌈(τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ)⌉₊ : ℝ) < importedConstantSizeC k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ)⌉₊ ≤ k * k * importedConstantSizeC k := by
    intro i
    have hGammaUpper := hGammaBound i i.isLt
    have hGammaLower := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ) := mul_nonneg (by linarith) hSizePos2.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (importedConstantSizeC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hSizePos2.le
    have h4 : (importedConstantSizeC k : ℝ) ≤ (k : ℝ) ^ 2 * (importedConstantSizeC k : ℝ) := le_mul_of_one_le_left hSizePos2.le hK2
    have h3 : (⌈(γ i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ)⌉₊ : ℝ) ≤ ((k * k * importedConstantSizeC k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ)⌉₊, hCeilLt l⟩,
      fun i => ⟨⌈(γ i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (importedConstantSizeC k : ℝ) ≤ hg2 i f)), ?_, ?_, ?_⟩

  · unfold ApproximatesRuleData
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hSizePos2.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ))
      have h3 : (τ l + hEvalAux7 k / k + 3 / (importedConstantSizeC k : ℝ)) * (importedConstantSizeC k : ℝ) = (τ l + hEvalAux7 k / k) * (importedConstantSizeC k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hSizePos2.ne']
      unfold roundedWeight
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hSizePos2]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hSizePos2, h3]
        apply max_le <;> linarith
    · intro i
      unfold roundedThreshold
      dsimp only
      rw [le_div_iff₀ hSizePos2]
      exact Nat.le_ceil _
  · unfold DegreeBalance
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold adjustedWeightThreshold nonnegativeOffsetGap hShiftEq3 roundedThreshold
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hCoeffBound16, hCoeffAux2, hRatioBound9, hParamBound⟩ := growth_scale_step_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ growthScale k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hMuLe7 : stageError k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * errorThreshold2 k s := by
        unfold stageError
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hRatioBound9
      have hCeilLe11 : (⌈(γ ↑i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ)⌉₊ : ℝ) / (importedConstantSizeC k : ℝ) ≤
          γ ↑i + 2 * hEvalAux7 k + 1 / (importedConstantSizeC k : ℝ) := by
        have h5 : (γ ↑i + 2 * hEvalAux7 k + 1 / (importedConstantSizeC k : ℝ)) * (importedConstantSizeC k : ℝ) =
            (γ ↑i + 2 * hEvalAux7 k) * (importedConstantSizeC k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hSizePos2.ne'
        rw [div_le_iff₀ hSizePos2, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hSizePos2.le)).le
      refine weighted_threshold_add_errors_le (k : ℝ) (importedConstantSizeC k : ℝ) (growthScale k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (growthScale k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-growthScale k s (↑i + 1)) * h12) heC hCoeffBound16 hCoeffAux2 hRatioBound9 hParamBound hMuLe7 hi.2.1
        (hGammaBound i i.isLt) hCeilLe11 ?_
      refine le_weighted_sum_max_zero _ (k : ℝ) (importedConstantSizeC k : ℝ) _ (errorThreshold2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => hg2 ↑i f) hK0.le hSizePos2 (by linarith) hRatioBound9 hCardPhiLeK (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold nonnegativeOffsetGap hShiftEq3
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hCoeffBound16, -, hRatioBound9, -⟩ := growth_scale_step_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : growthScale k s (↑i + 1) - 2 * growthScale k s (↑i + 1 - 1) - 4 * errorThreshold2 k s ≤ growthScale k s (↑i + 1) := by linarith
      exact weighted_sum_max_zero_le _ (k : ℝ) (growthScale k s (↑i + 1)) _ (errorThreshold2 k s) (fun f => g ↑i f)
        (fun f => hg2 ↑i f) hK0.le hcpos.le hb hRatioBound9 hCardPhiLeK
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end ArithmeticCore.ConstantTuple2
