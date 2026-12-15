/- Reading edition
Combines logarithmic height estimates for products with weighted degree and scaling bounds
to control the enlarged system and its nonzero auxiliary integer.
-/

import P.Arithmetic.E.ExtendedSetupSpecifications

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

namespace HeightTransferBounds

theorem logHeight_mul_le2 (a b : ℤ) : integerLogHeight (a * b) ≤ integerLogHeight a + integerLogHeight b := by
  unfold integerLogHeight
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem integer_log_height_prod_le {α : Type} (t : Finset α) (x : α → ℤ) : integerLogHeight (∏ i ∈ t,
    x i) ≤ ∑ i ∈ t, integerLogHeight (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [integerLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le2 _ _).trans (by linarith)

theorem weighted_degree_le_total_degree_mul {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    weightedDegree2 w U ≤ U.totalDegree * B := by
  unfold weightedDegree2
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem scaleConst_cast (n k : ℕ) : (stageCount n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [stageCount]

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2
  rw [Nat.ceil_le, scaleConst_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem slack_pos_le_one_div_forty (k : ℕ) (hk : 1 ≤ k) : 0 < smallSlack k ∧ smallSlack k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPowSix : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold smallSlack
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inv_weight_scale_pos_le_quarter (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (stageCount n k : ℝ) ∧ 1 / (stageCount n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hFourLe : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [scaleConst_cast]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) hFourLe⟩

theorem homogenizing_weight_nonneg (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ baseWeight3 n k := by
  have := slack_pos_le_one_div_forty k hk
  have := inv_weight_scale_pos_le_quarter n k hk
  unfold baseWeight3
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem max_weight_mul_hom_weight_le (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hKLeKFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have hkNe : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have hnSuccNe : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold baseWeight3 smallSlack weightDenominator
    rw [scaleConst_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end HeightTransferBounds

open HeightTransferBounds in
theorem height_transfer_bounds : HeightTransferBounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs hsBound J z ρ u g τ γ M hJPos hC hM hMSpec
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hFourK : (weightDenominator k : ℝ) = 4 * k := by simp [weightDenominator]
  have hCardBound : (hSecondCoord k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [hSecondCoord]
  have hBoundN := homogenizing_weight_nonneg n k hk
  have hT := max_weight_mul_hom_weight_le n k hk hnk
  obtain ⟨he0, he1⟩ := slack_pos_le_one_div_forty k hk
  obtain ⟨hr0, hr1⟩ := inv_weight_scale_pos_le_quarter n k hk
  have hThreeFortieth : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ variableWeights (s := s) n k τ u l ∧ variableWeights (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ∧ (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ≤ 1 / 4
      have hDegBound : (ackermannBound2 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast hLamSqBound n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hBoundN, ?_⟩
      calc (ackermannBound2 n k τ l : ℝ) * baseWeight3 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k :=
            mul_le_mul_of_nonneg_right hDegBound hBoundN
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ baseWeight3 n k ∧ baseWeight3 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 hBoundN
      exact ⟨hBoundN, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (weightDenominator k : ℝ)) ∧ 1 / (4 * (weightDenominator k : ℝ)) ≤ 1 / 4
        rw [hFourK]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℝ) * baseWeight3 n k ∧
          (weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℝ) * baseWeight3 n k ≤ 1 / 4
        have hHeightBound : (weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := weighted_degree_le_total_degree_mul (ackermannBound2 n k τ) (u j f) ((n + 1) * k ^ 2) (fun l =>
              hLamSqBound n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hBoundN, ?_⟩
        calc (weightedDegree2 (ackermannBound2 n k τ) (u j f) : ℝ) * baseWeight3 n k ≤ (k : ℝ) * (((n :
            ℝ) + 1) * (k : ℝ) ^ 2) * baseWeight3 n k :=
              mul_le_mul_of_nonneg_right hHeightBound hBoundN
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseWeight3 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + smallSlack k) / (weightDenominator k : ℝ) ∧ (1 / 4 + smallSlack k) / (weightDenominator k : ℝ) ≤ 1 / 4
        rw [hFourK]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / (weightDenominator k : ℝ) ∧
          (1 / (stageCount n k : ℝ) + 2 * smallSlack k) / (weightDenominator k : ℝ) ≤ 1 / 4
        rw [hFourK]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hInductive : ∀ j < s, (∀ f, g j f ≤ hSecondCoord k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      integerLogHeight (eval z (u j f)) ≤ (weightDenominator k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ levelWeight3 k γ j ∧
      levelWeight3 k γ j + 1 / (hSecondCoord k : ℝ) ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / (weightDenominator k * J)) := by
    intro j hj
    obtain ⟨hf, hEvalPos, hDvdM, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hEvalPos, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold hSecondCoord
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [hFourK]
      have := mul_le_mul_of_nonneg_right hK hJPos.le
      linarith [(hf f).2.2.2]
    · unfold levelWeight3
      rw [hFourK]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / (weightDenominator k * J)) =
          (∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [hFourK]
        ring
      rw [hsum]
      unfold levelWeight3
      rw [hFourK, hCardBound]
      have hReciprocalBound : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, hInductive, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have hHeightProd : integerLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, integerLogHeight (eval z (u j f)) :=
      (integer_log_height_prod_le _ _).trans (Finset.sum_le_sum fun j _ => integer_log_height_prod_le _ _)
    have hSumLe : ∑ j : Fin s, ∑ f, integerLogHeight (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have hSumConst : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have hCardPhiLeK : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have hKLeKNinth : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have hSquareLeNinth : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have hCardLe : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK hCardPhiLeK (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right hKLeKNinth hJPos.le
    have hB := mul_le_mul_of_nonneg_right hCardLe (by linarith : (0 : ℝ) ≤ J / 4)
    have hNonneg : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) hJPos.le
    have hHeightM := logHeight_mul_le2 M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [hCardBound, hFourK]
    nlinarith

end ArithmeticCore.E.PositivelyHomogeneous
