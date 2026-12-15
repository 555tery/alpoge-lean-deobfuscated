/- Reading edition
Combines logarithmic and exponential estimates to choose approximation parameters and
bound the accumulated error by one quarter.
-/

import P.NumberFields.B.BoundedPresentationDuplicateExcerpt

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module ArithmeticCore.NumberFields.TraceDualApproximation

private theorem approximation_scale_bounds (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ dual_core_variant F ∧ 1 ≤ logApproximationScale F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logApproximationScale F) ∧
      idealApproximationConstant F ≤ Real.exp (logApproximationScale F) ∧ (1 : ℝ) ≤
          ⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ ∧
      2 * (⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ : ℝ) ≤ Real.exp (3 * logApproximationScale F) := by
  have hOneLeDeg2 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hClogFormula : (dual_core_variant F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [dual_core_variant]
  have hClogLeFinrank : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hTwoLe20 : (2 : ℝ) ≤ dual_core_variant F := by rw [hClogFormula]; linarith
                                                        [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have hClogAddTwoLe : (dual_core_variant F : ℝ) ≤ 3 * finrank ℚ F := by rw [hClogFormula]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hFieldConstantNonneg : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : idealApproximationConstant F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := rfl
  have hOneLeExpFieldConstant : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hFieldConstantNonneg
  have hTwiceRankSqLe : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ idealApproximationConstant F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have hTwoLeFieldBound : 2 ≤ idealApproximationConstant F := by nlinarith
  have hExpFactorization : Real.exp (logApproximationScale F) = 3 * idealApproximationConstant F * Real.exp (logRootDiscriminant F) := by
    unfold logApproximationScale
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * idealApproximationConstant F ≤ Real.exp (logApproximationScale F) := by
    rw [hExpFactorization]; nlinarith
  have hX1 : 1 ≤ logApproximationScale F := by
    unfold logApproximationScale
    have hOneLeLogTriple : 1 ≤ Real.log (3 * idealApproximationConstant F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have hDegLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (logApproximationScale F) := by nlinarith
  set x : ℝ := 8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hTwoLe20, hX1, hDegLeExp, by linarith, hg1, ?_⟩
  have hCubeLeExp : (3 * idealApproximationConstant F) ^ 3 ≤ Real.exp (3 * logApproximationScale F) := by
    rw [show 3 * logApproximationScale F = (3 : ℕ) * logApproximationScale F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * idealApproximationConstant F := by
    rw [hx]
    have hμ0 : 0 ≤ idealApproximationConstant F := by linarith
    have h1 : (dual_core_variant F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hXLeTwelveSq : x ≤ 12 * idealApproximationConstant F ^ 2 := by nlinarith
  nlinarith

private theorem log_parameter_bounds (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hOneLeDeg2 : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hDegPos6 : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLogDLeX : Real.log d ≤ X := (Real.log_le_iff_le_exp hDegPos6).2 hd
  have hTwoLe20 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hLogPowLe : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hDegPos6.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hTwoXLe : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exponential_parameter_bounds (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hOneLeDeg2 : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hXPos8 : 0 < X := by linarith
  have hFourLeLSq : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have hLXLeHalf : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hXLeQuarter : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hXPos8.le]
  have hLLe7 : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hFourLeQ : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hDegPos6 : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hDegSqLe2 : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hDegPos6 hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have hTwoPowSuccLeExp : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast two_pow_le_exp (l + 1)
  have hEightLeExp : (8 : ℝ) ≤ Real.exp 3 := by
    have := two_pow_le_exp 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hDegSqLe2 hTwoPowSuccLeExp (by positivity) (Real.exp_pos _).le) hEightLeExp (by norm_num)
      (by positivity)
  have hExpPowEq : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hHouseProductBound : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [hExpPowEq]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hHouseProductBound (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := two_pow_le_exp (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul hEightLeExp hDegSqLe2 (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hExpFive : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hExpFive]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hProductLeExpProduct : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLXLeExp : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLXLeExp (by positivity)
          (by positivity)
      have hOneLeExpProduct : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          hTwoPowSuccLeExp.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul hEightLeExp hd hDegPos6 (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem one_add_le_exp_of_le_exp {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem total_error_le_quarter (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hOneLeDeg2 : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLDef
  have hL : (2 : ℝ) ≤ L := by rw [hLDef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hLNonneg : (0 : ℝ) ≤ L := by linarith
  have hXPos8 : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hLXLeHalf : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hLNonneg hXPos8) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hXLeQuarter : X ≤ Q / 4 := by
    have := mul_nonneg hXPos8 (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have hLLe7 : L ≤ L * X := by nlinarith
  have hFourLeQ : 4 ≤ Q := by rw [hQ]; nlinarith
  have hTwoLeExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have hExpPowEq : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := two_pow_le_exp
  have hDegSqLe2 : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have hEightLeExp : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine one_add_le_exp_of_le_exp ?_ (by positivity)
    rw [hExpPowEq]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hTwoPowTripleLeExp : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hTwoPowSuccLeExp2 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEqScaledQ : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hBounds2 : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hSecondTermBound : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [hExpPowEq]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have hExpNegFourLe : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hExpNegHalfEq : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hExpNegQuarterEq : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hExpNegHalfEq, hExpNegQuarterEq, hExpEqScaledQ]
  have hSecondTermBound2 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNegFourLe
  have hScaledSumBound : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNegFourLe
  have hDecayProductLe : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNegFourLe
  linarith

theorem parameter_choice_assembly2 : boundedPresentationReduction := by
  intro hExistsWeightedScale hSqrtBound hCD hTruncatedSupportFiber hSupportFiberLimit hKC F _ _
  classical
  obtain ⟨hTwoLe20, hX1, hDegLeExp, hFieldBound, hg1, hg3⟩ := approximation_scale_bounds F
  set l := dual_core_variant F with hl
  set X := logApproximationScale F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ with hg
  obtain ⟨sc, c, hScaleSpec, hfr, hwt⟩ := hExistsWeightedScale F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hOneLeG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hGPos : 0 < G := by linarith
  obtain ⟨basisData, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set epsHalf : ℝ := Real.exp (-(Λ / 2)) with hErrPos2
  set epsQuarter : ℝ := Real.exp (-(Λ / 4)) with hEvalC
  set epsScaled : ℝ := epsQuarter / (5 * d * D + 1) with hEpsSpec3
  have hD0 : 0 < D := by positivity
  have hTwoLeLength : 2 ≤ l := by exact_mod_cast hTwoLe20
  have hOneLeDeg2 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hSqrtInput, hLogSumLeA⟩ := log_parameter_bounds l X d g hTwoLeLength hX1 hOneLeDeg2 hDegLeExp hg1 hg3
  obtain ⟨hLambdaBase, hLambdaUpper, hLambdaLower, hPowLeLambda, hLambdaSpec⟩ := exponential_parameter_bounds l X d hTwoLeLength hX1 hOneLeDeg2 hDegLeExp
  have hScaleEstimate := total_error_le_quarter l X d g hTwoLeLength hX1 hOneLeDeg2 hDegLeExp hg1 hg3
  obtain ⟨s', hSqrtSpec, hs'⟩ := hSqrtBound F (fun i => value2 sc (c i)) G D epsQuarter hOneLeG ⟨basisData, b', hb, hb'⟩ hSqrtInput
    (Real.exp_pos _) hLambdaBase
  let S : Set F := {h | hasIntegralTracePairings (fun i => value2 sc (c i)) h ∧
    nearTraceDual (fun i => value2 sc (c i)) ((s' : F) * h) epsScaled}
  have hEpsAuxPos : 0 < epsScaled := by positivity
  obtain ⟨a, ha0, hHouseBound, haS⟩ := hCD F S D epsQuarter
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := approx_finset_sum (s' : F) epsScaled t fun x hx => ht hx
    refine hs' _ h1 (approx_mono3 h2 ?_)
    rw [hEpsSpec3, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := hHouseBound.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨truncatedFiber, htf, hTruncatedFiberSpec⟩ := hTruncatedSupportFiber F a A ha0 hHouseLeExp
  have hAX : logApproximationScale F + Real.log (2 * G) ≤ A := hLogSumLeA
  obtain ⟨invLambdaPow, hti, hTAux15⟩ := hSupportFiberLimit F (fun i => value2 sc (c i)) G a A hOneLeG
      ⟨basisData, b', hb, hb'⟩ ha0 hHouseLeExp hAX
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) truncatedFiber) invLambdaPow
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have hScaleRestrict : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have hTruncatedFiberRestrict : ∀ j, s (e₃ j) = truncatedFiber j := fun j => by simp [s, e₃]
  have hLimitFiberRestrict : ∀ j, s (e₄ j) = invLambdaPow j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set houseBound : ℝ := Real.exp (200 * l * X) with hEntropyB
  have hOneLeHouseBound : 1 ≤ houseBound := Real.one_le_exp (by positivity)
  have hHouseUniform : ∀ i, house ((s i : 𝓞 F) : F) ≤ houseBound := by
    have hTwoXLe : 0 ≤ (l : ℝ) * X := by positivity
    have hTwoXLeLX : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hTwoLe20 (by linarith only [hX1])
    have hThreeXLeScaledLX : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hTwoLe20]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hScaleSpec i).1.trans (hg3.trans (Real.exp_le_exp.2 hThreeXLeScaledLX))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hSqrtSpec.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hTwoXLe]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc idealApproximationConstant F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hFieldBound (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ houseBound := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hTwoXLeLX, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hTwoXLe]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set housePower : ℝ := houseBound ^ (l + 1 + 1 + 3 * l + (l + 1)) with hExpPowEq
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hHouseUniform, ?_⟩
  have hCNonneg : 0 ≤ C := by positivity
  refine bounded_presentation_of_approx s sc e₁ hScaleRestrict c G hGPos hc b' hb hb' epsHalf C housePower Λ (Real.exp_pos _) hCNonneg
    (house_monomial_le_pow s houseBound hOneLeHouseBound hHouseUniform) ?_ hLambdaUpper hKC hLambdaLower hPowLeLambda
  intro Y ξ η hEta hEtaBound hξ
  obtain ⟨h, hBoundAux, hTraceAux⟩ := exists_trace_approx_of_linear s sc e₁ hScaleRestrict c G hGPos hc b' hb hb' Y ξ η hEta hξ
  have hnd := approx_mul_omitted_generator s sc e₁ hScaleRestrict k₂ hk₂ c G hGPos hc b' hb hb' basisData Y ξ η C hEta hCNonneg hξ h hTraceAux
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨hBoundAux, approx_mono3 hnd (by
    refine le_trans ?_ hLambdaSpec
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hEtaBound (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hCNonneg hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hTraceError : ∀ J, |((Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * housePower) := by
    intro J
    have h1 := hTraceAux ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := house_monomial_le_pow s houseBound hOneLeHouseBound hHouseUniform J
    calc _ ≤ |((Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)| +
          |Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * housePower + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hEta hCNonneg))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * housePower) := by ring
  refine ⟨h, dual_of_near_integral_trace h fun x => ?_, hTraceAux⟩
  obtain ⟨m, hm⟩ := near_integral_trace_of_bounds s sc e₁ hScaleRestrict truncatedFiber e₃ hTruncatedFiberRestrict invLambdaPow e₄ hLimitFiberRestrict hdisj c G hGPos hc b'
    hb basisData h hBoundAux ξ (η * (1 + C * housePower)) hTraceError a epsQuarter hδ (2 ^ l * (Real.exp A + 2)) housePower
    (Real.exp (10 * l * A)) hTruncatedFiberSpec (fun J =>
        (house_monomial_le_pow truncatedFiber houseBound hOneLeHouseBound (fun j => hTruncatedFiberRestrict j ▸ hHouseUniform (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeHouseBound (by omega)))
    hTAux15 x
  refine ⟨m, hm.trans (le_trans ?_ hScaleEstimate)⟩
  have hEtaMulLe : η * (1 + C * housePower) ≤ epsHalf * (1 + C * housePower) :=
    mul_le_mul_of_nonneg_right hEtaBound (by positivity)
  have hExpANonneg : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end ArithmeticCore.NumberFields
