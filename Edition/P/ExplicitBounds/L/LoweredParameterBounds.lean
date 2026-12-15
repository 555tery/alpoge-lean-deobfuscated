/- Reading edition
Proves log height subadditivity for products, positivity and size estimates for the
scaling constants, cardinality bounds for the lifted index types, and nonnegativity of the
target exponents under a certificate hypothesis.
-/

import P.ExplicitBounds.L.LoweredSystemConstruction

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory MvPolynomial

private theorem logHeight_mul_le2 (a b : ℤ) : ArithmeticCore.integerLogHeight (a * b) ≤
    ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  unfold ArithmeticCore.integerLogHeight
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem logHeight_prod_le {α : Type} (t : Finset α) (x : α → ℤ) :
    ArithmeticCore.integerLogHeight (∏ i ∈ t, x i) ≤ ∑ i ∈ t, ArithmeticCore.integerLogHeight (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ArithmeticCore.integerLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le2 _ _).trans (by linarith)

private theorem weightedDegree_le {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    weightedDegree w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem scaleFactor_cast {n k : ℕ} :
    (scaleFactor2 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [scaleFactor2]

private theorem bound_le2 {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    scaledWeight n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [scaledWeight, Nat.ceil_le, scaleFactor_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem slack_pos_and_le {k : ℕ} (hk : 1 ≤ k) :
    0 < slackEpsilon k ∧ slackEpsilon k ≤ 1 / 40 := by
  have hOneLeKSix : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold slackEpsilon; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem inv_scale_pos_and_le {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (scaleFactor2 n k : ℝ) ∧ 1 / (scaleFactor2 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [scaleFactor_cast]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem baseExponent_bounds {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ baseExponent n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseExponent n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hKLeKFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * baseExponent n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold baseExponent slackEpsilon fourK
    rw [scaleFactor_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold baseExponent
    have := (slack_pos_and_le hk).1
    have := (inv_scale_pos_and_le (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem card_le_sizeBound (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (LiftedVar ι φ s) ≤ sizeBound k ∧
      Fintype.card (LiftedEqIdx κ φ s) ≤ sizeBound k ∧
      Fintype.card φ ≤ sizeBound k ∧ n ≤ sizeBound k ∧ s ≤ sizeBound k ∧ k < sizeBound k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have hKSqLeKEighth : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hSurj : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [sizeBound, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem target_exponents_valid (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {degreeBound7 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (hIndexJ : 0 < J) (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ) (hM : M
        ≠ 0)
    (hLogHeightLe3 : ArithmeticCore.integerLogHeight M ≤ k * J) :
    (∀ l, 0 ≤ targetExponent (s := s) n k τ u l ∧ targetExponent (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ sizeBound k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ productValue s z u M ∧ ArithmeticCore.integerLogHeight (eval z (u j f)) ≤ (fourK k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ shiftedGamma k γ j ∧
      shiftedGamma k γ j + 1 / (sizeBound k : ℝ) ≤
        ∑ f, g j f * (ArithmeticCore.integerLogHeight (eval z (u j f)) / (fourK k * J))) ∧
    productValue s z u M ≠ 0 ∧
      ArithmeticCore.integerLogHeight (productValue s z u M) ≤ (sizeBound k : ℝ) * (fourK k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hCastFourK : (fourK k : ℝ) = 4 * k := by simp [fourK]
  have hCastThousandKEighth : (sizeBound k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [sizeBound]
  obtain ⟨threshold, hT⟩ := baseExponent_bounds hk hnk
  obtain ⟨he0, he1⟩ := slack_pos_and_le hk
  obtain ⟨hr0, hr1⟩ := inv_scale_pos_and_le (n := n) hk
  have hThreeDivFortyKLe : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hUniformLeSuccMulKSq : ∀ l, (scaledWeight n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast bound_le2 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (scaledWeight n k τ l : ℝ) * baseExponent n k ∧
        (scaledWeight n k τ l : ℝ) * baseExponent n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (hUniformLeSuccMulKSq l) threshold]⟩
    · change 0 ≤ baseExponent n k ∧ baseExponent n k ≤ 1 / 4
      exact ⟨threshold, by nlinarith [mul_le_mul_of_nonneg_right hN1 threshold]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (fourK k : ℝ)) ∧ 1 / (4 * (fourK k : ℝ)) ≤ 1 / 4
        rw [hCastFourK]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (weightedDegree (scaledWeight n k τ) (u j f) : ℝ) * baseExponent n k ∧
          (weightedDegree (scaledWeight n k τ) (u j f) : ℝ) * baseExponent n k ≤ 1 / 4
        have hE : (weightedDegree (scaledWeight n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (weightedDegree_le (u j f) fun l => bound_le2 (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE threshold, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + slackEpsilon k) / (fourK k : ℝ) ∧
          (1 / 4 + slackEpsilon k) / (fourK k : ℝ) ≤ 1 / 4
        rw [hCastFourK, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (scaleFactor2 n k : ℝ) + 2 * slackEpsilon k) / (fourK k : ℝ) ∧
          (1 / (scaleFactor2 n k : ℝ) + 2 * slackEpsilon k) / (fourK k : ℝ) ≤ 1 / 4
        rw [hCastFourK, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, hAux, hFamilyCondition, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hAux, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold sizeBound
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [hCastFourK]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK hIndexJ.le]
    · exact div_nonneg (add_nonneg hFamilyCondition (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (ArithmeticCore.integerLogHeight (eval z (u j f)) / (fourK k * J)) =
          (∑ f, (g j f : ℝ) * (ArithmeticCore.integerLogHeight (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hCastFourK]
        ring
      have hReciprocalBound : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, shiftedGamma, hCastFourK, hCastThousandKEighth]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have hEvalProductBound : ArithmeticCore.integerLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc ArithmeticCore.integerLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f,
          ArithmeticCore.integerLogHeight (eval z (u j
          f)) :=
            (logHeight_prod_le _ _).trans (Finset.sum_le_sum fun j _ => logHeight_prod_le _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have hSurj : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have hKLeKNinth : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [productValue, hCastThousandKEighth, hCastFourK]
    nlinarith [logHeight_mul_le2 M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right hKLeKNinth hIndexJ.le,
      mul_le_mul_of_nonneg_right hSurj (by linarith : (0 : ℝ) ≤ J / 4)]

end ArithBounds.WeightedHomogenization
