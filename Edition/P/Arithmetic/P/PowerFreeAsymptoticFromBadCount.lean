/- Reading edition
Combines Möbius truncation, periodic counts, root estimates and tail bounds to derive a
power-free value asymptotic with error O(X^(1−η/2)) from a bad-count estimate.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

private lemma squarefree_power_root_count_le_rpow (hR : SquarefreePowerRootCountBound) (hO :
    PrimeFactorExponentialBound) {f : ℤ[X]} {k : ℕ}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, Squarefree d → (rootCountMod2 f (d ^ k) : ℝ) ≤ K * (d : ℝ) ^ ε := by
  obtain ⟨C₀, hC₀⟩ := hR f k hf hr hk
  obtain ⟨C₁, hC₁⟩ := hO f.natDegree ε hε
  refine ⟨C₀ * max C₁ 0, mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _), fun d hd => ?_⟩
  have hBasicBound : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  calc (rootCountMod2 f (d ^ k) : ℝ) ≤ C₀ * (f.natDegree : ℝ) ^ d.primeFactors.card := by
        exact_mod_cast hC₀ d hd
    _ ≤ C₀ * (max C₁ 0 * (d : ℝ) ^ ε) := by
        refine mul_le_mul_of_nonneg_left ((hC₁ d hBasicBound).trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = C₀ * max C₁ 0 * (d : ℝ) ^ ε := by ring

private lemma natAbs_eval_le_coeffSum_mul_pow (f : ℤ[X]) {m X : ℕ} (hm : 1 ≤ m) (hIff : m ≤ X) :
    (f.eval ((m : ℕ) : ℤ)).natAbs ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) * X ^ f.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hIff i).trans (Nat.pow_le_pow_right (by omega) ?_))
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private lemma eval_prime_factor_exp_le_rpow (hO : PrimeFactorExponentialBound) {f : ℤ[X]} (hr : 1 ≤ f.natDegree) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤ A * (X : ℝ) ^ (η / 4) := by
  set r := f.natDegree
  set H := ∑ i ∈ Finset.range (r + 1), (f.coeff i).natAbs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hε : 0 < η / (4 * r) := by positivity
  obtain ⟨C₂, hC₂⟩ := hO 2 (η / (4 * r)) hε
  refine ⟨max C₂ 0 * (H : ℝ) ^ (η / (4 * r)), mul_nonneg (le_max_right _ _) (by positivity),
    fun m X hm hIff h0 => ?_⟩
  have hn : 1 ≤ (f.eval ((m : ℕ) : ℤ)).natAbs := Int.natAbs_pos.mpr h0
  have hle : ((f.eval ((m : ℕ) : ℤ)).natAbs : ℝ) ≤ (H : ℝ) * (X : ℝ) ^ r := by
    exact_mod_cast natAbs_eval_le_coeffSum_mul_pow f hm hIff
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  calc (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card
        ≤ max C₂ 0 * ((f.eval ((m : ℕ) : ℤ)).natAbs : ℝ) ^ (η / (4 * r)) := by
        have h := hC₂ _ hn
        push_cast at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ ≤ max C₂ 0 * ((H : ℝ) * (X : ℝ) ^ r) ^ (η / (4 * r)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle hε.le) (le_max_right _ _)
    _ = max C₂ 0 * (H : ℝ) ^ (η / (4 * r)) * (X : ℝ) ^ (η / 4) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hX,
          show (r : ℝ) * (η / (4 * r)) = η / 4 by field_simp]
        ring

private lemma sum_rpow_le_rpow_one_add {s : Finset ℕ} {Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hs : s.card ≤ Z)
    (hSizeRelation : ∀ d ∈ s, d ≤ Z) : ∑ d ∈ s, (d : ℝ) ^ ε ≤ (Z : ℝ) ^ (1 + ε) := by
  calc ∑ d ∈ s, (d : ℝ) ^ ε ≤ s.card • (Z : ℝ) ^ ε :=
        Finset.sum_le_card_nsmul _ _ _ fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hSizeRelation d hd) hε
    _ ≤ (Z : ℝ) * (Z : ℝ) ^ ε := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (Z : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add' (Nat.cast_nonneg _) (by linarith), Real.rpow_one]

private lemma floor_fourth_root_rpow_le {X : ℝ} (hX : 1 ≤ X) {z : ℝ} (hz : z ≤ 0) :
    (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ 2 ^ (-z) * X ^ (z / 4) := by
  have hT1 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hYBound : (1 : ℝ) ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hT1)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
  calc (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ (X ^ (1 / 4 : ℝ) / 2) ^ z :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hz
    _ = 2 ^ (-z) * X ^ (z / 4) := by
        rw [Real.div_rpow (by linarith) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num), show 1 / 4 * z = z / 4 by ring, div_eq_mul_inv, mul_comm]

private lemma mul_rpow_le_rpow_of_one_add_le {X a b : ℝ} (hX : 1 ≤ X) (h : 1 + a ≤ b) : X * X ^ a ≤ X ^ b := by
  calc X * X ^ a = X ^ (1 + a) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX h

theorem power_free_asymptotic_of_bad_count2 : ∀ (hT : PowerFreeCountTruncationBound) (hL : LargePowerDivisorCountBound)
    (hS : MoebiusCountErrorBound) (hP : PeriodicDivisibilityCountBound)
    (hR : SquarefreePowerRootCountBound) (hO : PrimeFactorExponentialBound) (hD : PowerFreeDensityTailBound)
        (hW : PowerSumTailBound), PowerFreeAsymptoticOfBadCount := by
  intro hT hL hS hP hR hO hD hW f k η hf hr hk hEta hEtaLe hBadCard
  obtain ⟨DeductionBoxBound, hCB⟩ := hBadCard
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 100 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; norm_num
  obtain ⟨K, hK0, hK⟩ := squarefree_power_root_count_le_rpow hR hO hf hr (by omega : 1 ≤ k) hε0
  obtain ⟨K₂, hKTwoNonneg, hK₂⟩ := squarefree_power_root_count_le_rpow hR hO hf hr (k := 2) (by norm_num) hε0
  obtain ⟨C', hC'⟩ := hD f k K ε hk hε0 (by norm_num [hε]) hK
  obtain ⟨countingCurveCriterion, hCApply⟩ := hW (2 - ε) (by norm_num [hε])
  obtain ⟨A, hNonneg, hA⟩ := eval_prime_factor_exp_le_rpow hO hr hEta
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hr
  have hkBound6 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (-(ε - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨c1_2, hcLarge⟩ : ∃ c1_2 : ℝ, c1_2 = |DeductionBoxBound| + K₂ * |countingCurveCriterion| * c + K₂ := ⟨_, rfl⟩
  refine ⟨f.natDegree + A * c1_2 + K + |C'| * c, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX1
  · have h0 : (0 : ℝ) ^ (1 - η / 2) = 0 := Real.zero_rpow (by linarith)
    simp [powerFreeValueCount, h0]
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have hInd2 : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  set Y : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hYEq2 : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hYBound : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hOneLeY5 : (1 : ℝ) ≤ Y := by exact_mod_cast hYBound
  have hYPow2 : (Y : ℝ) ^ (ε - 1) ≤ c * (X : ℝ) ^ ((ε - 1) / 4) := by
    rw [hc]
    exact floor_fourth_root_rpow_le hx1 (by linarith)
  have hYPos2 : (Y : ℝ) ^ (1 + ε) ≤ (X : ℝ) ^ (1 / 4 * (1 + ε)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hYEq2 (by linarith)
  set S₁ := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * divisibleValueCount f (d ^ k) X
  set P := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod2 f (d ^ k) / (d : ℝ) ^ k
  have hsplit : |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤
      |(powerFreeValueCount f k X : ℝ) - S₁| + |S₁ - X * P| + X * |powerFreeDensitySeries f k - P| := by
    have e : (powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X =
        ((powerFreeValueCount f k X : ℝ) - S₁) + (S₁ - X * P) + (X : ℝ) * (P - powerFreeDensitySeries f k) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), abs_sub_comm P]
  have h1 := hT f k Y X (by omega) hfNe
  have h2 := hS f k Y X (by omega)
  have h3 := hC' Y hYBound
  have h4 := hL f k Y X hk hYBound
  have hZeroTerm : (Y : ℝ) * f.natDegree ≤ f.natDegree * (X : ℝ) ^ (1 - η / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hYEq2.trans (hInd2 _ _ (by linarith))) (Nat.cast_nonneg _)
  have hDiff3 : ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod2 f (d ^ k) : ℝ) ≤ K * (X : ℝ) ^ (1 - η / 2) := by
    calc ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod2 f (d ^ k) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y with Squarefree d, K * (d : ℝ) ^ ε :=
          Finset.sum_le_sum fun d hd => hK d (Finset.mem_filter.mp hd).2
      _ = K * ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (d : ℝ) ^ ε := by rw [Finset.mul_sum]
      _ ≤ K * (Y : ℝ) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left (sum_rpow_le_rpow_one_add hε0.le ?_ fun d hd => ?_) hK0
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _ ≤ K * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (hYPos2.trans (hInd2 _ _ (by linarith))) hK0
  have htail : (X : ℝ) * |powerFreeDensitySeries f k - P| ≤ |C'| * c * (X : ℝ) ^ (1 - η / 2) := by
    have hRev : (Y : ℝ) ^ (1 + ε - k) ≤ (Y : ℝ) ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le hOneLeY5 (by linarith)
    calc (X : ℝ) * |powerFreeDensitySeries f k - P| ≤ X * (|C'| * (c * (X : ℝ) ^ ((ε - 1) / 4))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hx0.le
          exact mul_le_mul (le_abs_self _) (hRev.trans hYPow2) (by positivity) (abs_nonneg _)
      _ = |C'| * c * (X * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ |C'| * c * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (mul_rpow_le_rpow_of_one_add_le hx1 (by linarith)) (by positivity)
  have hDivEq2 : ∀ e ∈ {e ∈ Finset.Ioc Y (Y * Nat.sqrt X) | Squarefree e},
      (divisibleValueCount f (e ^ 2) X : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) + K₂ * (e : ℝ) ^ ε := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hρ := hK₂ e he.2
    have hpc := (abs_le.mp (hP f (e ^ 2) X (Nat.one_le_pow _ _ (by omega)))).2
    have hq : (X : ℝ) * rootCountMod2 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
      calc (X : ℝ) * rootCountMod2 f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * (K₂ * (e : ℝ) ^ ε) / ((e ^ 2 : ℕ) : ℝ) := by
            gcongr
        _ = X * K₂ * ((e : ℝ) ^ ε / (e : ℝ) ^ 2) := by push_cast; ring
        _ = X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
            rw [show -(2 - ε) = ε - 2 by ring, Real.rpow_sub he0, Real.rpow_two]
    linarith
  have hXPowLeZ : ((Y * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
    calc ((Y * Nat.sqrt X : ℕ) : ℝ) = Y * (Nat.sqrt X : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul hYEq2 hs (by positivity) (by positivity)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hOneLeF : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      |countingCurveCriterion| * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
    calc _ ≤ ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), (e : ℝ) ^ (-(2 - ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ countingCurveCriterion * (Y : ℝ) ^ (1 - (2 - ε)) := hCApply Y _ hYBound
      _ ≤ |countingCurveCriterion| * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
          rw [show 1 - (2 - ε) = ε - 1 by ring]
          exact mul_le_mul (le_abs_self _) hYPow2 (by positivity) (abs_nonneg _)
  have hNormSq : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      (X : ℝ) ^ (3 / 4 * (1 + ε)) := by
    refine (sum_rpow_le_rpow_one_add (Z := Y * Nat.sqrt X) hε0.le ?_ fun e he => ?_).trans ?_
    · exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    · rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) hXPowLeZ (by linarith)
  have hs2 := Finset.sum_le_sum hDivEq2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs2
  have hb : (squarefreeValueCount2 f X : ℝ) ≤ |DeductionBoxBound| * (X : ℝ) ^ (1 - 3 * η / 4) :=
    (hCB X).trans (mul_le_mul (le_abs_self _) (hInd2 _ _ (by linarith)) (by positivity) (abs_nonneg _))
  have hA1 : (X : ℝ) * K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      K₂ * |countingCurveCriterion| * c * (X : ℝ) ^ (1 - 3 * η / 4) := by
    calc _ ≤ (X : ℝ) * K₂ * (|countingCurveCriterion| * (c * (X : ℝ) ^ ((ε - 1) / 4))) :=
          mul_le_mul_of_nonneg_left hOneLeF (by positivity)
      _ = K₂ * |countingCurveCriterion| * c * ((X : ℝ) * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ K₂ * |countingCurveCriterion| * c * (X : ℝ) ^ (1 - 3 * η / 4) :=
          mul_le_mul_of_nonneg_left (mul_rpow_le_rpow_of_one_add_le hx1 (by linarith)) (by positivity)
  have hA2 : K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      K₂ * (X : ℝ) ^ (1 - 3 * η / 4) :=
    mul_le_mul_of_nonneg_left (hNormSq.trans (hInd2 _ _ (by linarith))) hKTwoNonneg
  open scoped Classical in
  set s := {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
    ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} with hs
  have hFour2 := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at hFour2
  have hcard : (s.card : ℝ) ≤ c1_2 * (X : ℝ) ^ (1 - 3 * η / 4) := by
    have e : c1_2 * (X : ℝ) ^ (1 - 3 * η / 4) = |DeductionBoxBound| * (X : ℝ) ^ (1 - 3 * η / 4) +
        K₂ * |countingCurveCriterion| * c * (X : ℝ) ^ (1 - 3 * η / 4) + K₂ * (X : ℝ) ^ (1 - 3 * η / 4) := by rw [hcLarge]; ring
    linarith
  have hSumIdentity2 : ∑ m ∈ s, (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
      A * c1_2 * (X : ℝ) ^ (1 - η / 2) := by
    calc _ ≤ s.card • (A * (X : ℝ) ^ (η / 4)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
          rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm
          exact hA m X hm.1.1 hm.1.2 hm.2.1
      _ = s.card * (A * (X : ℝ) ^ (η / 4)) := nsmul_eq_mul _ _
      _ ≤ c1_2 * (X : ℝ) ^ (1 - 3 * η / 4) * (A * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * c1_2 * (X : ℝ) ^ (1 - η / 2) := by
          rw [show (1 : ℝ) - η / 2 = (1 - 3 * η / 4) + η / 4 by ring, Real.rpow_add hx0]
          ring
  have e : ((f.natDegree : ℝ) + A * c1_2 + K + |C'| * c) * (X : ℝ) ^ (1 - η / 2) =
      f.natDegree * (X : ℝ) ^ (1 - η / 2) + A * c1_2 * (X : ℝ) ^ (1 - η / 2) + K * (X : ℝ) ^ (1 - η / 2) +
        |C'| * c * (X : ℝ) ^ (1 - η / 2) := by ring
  linarith

end ArithmeticCore.PolynomialValues2
