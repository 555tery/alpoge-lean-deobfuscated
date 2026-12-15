/- Reading edition
Derives consequences of the height threshold and combines homogeneous evaluation and
integral size estimates to control the numerator, denominator, and value of a sheared
form.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace IndeterminateBoundsFromEvalAndSize

theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem heightThreshold_lower_bounds (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ factorizationConstant d q r ∧ d + cubicDegreeBound2 d ≤ factorizationConstant d q r ∧
      r ^ 4 * d ≤ factorizationConstant d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have h6 : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold factorizationConstant
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    h6.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem add_mul_le_of_mul_add_le {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (hOneLe2 : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast hOneLe2
  nlinarith

theorem integerLogHeight_of_ne_zero {n : ℤ} (hn : n ≠ 0) : integerLogHeight n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold integerLogHeight
  rw [max_eq_right h]

theorem log_house_pow_le8 (hHC : LogHouseNormProperties) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero =>
    have h := ((hHC F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, integerLogHeight]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(hHC F (x ^ n) x).1]

theorem bounds_of_heightThreshold_le {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ h) :
    1 ≤ onePlusLogAbsDiscriminant F ∧ onePlusLogAbsDiscriminant F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * onePlusLogAbsDiscriminant F ≤ h ∧ r * onePlusLogAbsDiscriminant F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F ≤ h ∧ finrank ℚ F * onePlusLogAbsDiscriminant F + cubicDegreeBound2 (finrank ℚ F) * onePlusLogAbsDiscriminant F ≤ h := by
  have hBasicBound : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hLBound2 : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 F
  obtain ⟨hK1, hK2, hThree⟩ := heightThreshold_lower_bounds (finrank ℚ F) q r
  have hConstPos2 : 1 ≤ factorizationConstant (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ factorizationConstant (finrank ℚ F) q r → B + m * onePlusLogAbsDiscriminant F ≤ h :=
    fun m hm => add_mul_le_of_mul_add_le hm hConstPos2 (by linarith) hB hC
  have h1 := key 1 hConstPos2
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ hBasicBound) hThree))
  have h4 := key _ hThree
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨hLBound2, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem sheared_num_den_value_log_house_bounds (hPartition4 : HomogeneousEvalLogHouseBound) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : ShearedFormData F r} (hB : 0 ≤ B) (hR : R.Good q G a b B)
    (hC : (factorizationConstant (finrank ℚ F) q r : ℝ) * (onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b)) :
    logHouse R.num ≤ 2 * StatementData.ht ((a : F) / b) ∧ logHouse R.den ≤ 2 * StatementData.ht ((a : F) / b) ∧
      logHouse (R.value2 G) ≤ (2 * q + 1) * StatementData.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with hdDef
  set h : ℝ := StatementData.ht ((a : F) / b) with hHDef2
  set L : ℝ := onePlusLogAbsDiscriminant F with hLDef3
  obtain ⟨hLBound2, hLSuccEq, -, hk, -, -, -⟩ := bounds_of_heightThreshold_le hB hC
  have hnum : logHouse R.num ≤ 2 * h := by
    have h1 : logHouse R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.numLogLe
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr hLBound2)]
  have hden : logHouse R.den ≤ 2 * h := by
    have h1 : logHouse R.den ≤ h + L := hR.denLogLe
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have routing_lower_bound : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := hPartition4 F q (R.tripleForm G) _ R.num R.den hR.baseData20 hB' hR.coeff
  have hmax : max (logHouse R.num) (logHouse R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have routing_lower_bound : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e3 : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have hEstimate12 : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) hLBound2
  show logHouse (evalBinaryForm (R.tripleForm G) R.num R.den) ≤ _
  linarith

end IndeterminateBoundsFromEvalAndSize

open IndeterminateBoundsFromEvalAndSize in
theorem sheared_size_bounds_of_logHouse : IndeterminateBoundsFromEvalAndSize := by
  intro hPartition4 hHC F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with hdDef
  set h : ℝ := StatementData.ht ((a : F) / b) with hHDef2
  set L : ℝ := onePlusLogAbsDiscriminant F with hLDef3
  have hBasicBound : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hBasicBound
  have hdNonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hQPos3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hLBound2, hLSuccEq, hLower, -, hRankAux, hUpperAux2, hDerivCont⟩ := bounds_of_heightThreshold_le hB hC
  obtain ⟨hnum, hden, hV⟩ := sheared_num_den_value_log_house_bounds hPartition4 hB hR hC
  have hhNonneg2 : 0 ≤ h := by linarith
  have hdAux5 : 0 ≤ (d : ℝ) * L := by positivity
  have hAux11 : 0 ≤ (cubicDegreeBound2 d : ℝ) * L := by positivity
  have hDegreeBound : (d : ℝ) * L ≤ h := by linarith
  have hrFourth : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ logHouse (R.value2 G) := (hHC F (R.value2 G) 1).2.2.2.1
  have hNBound : 0 ≤ logNorm2 (R.value2 G) := ((hHC F (R.value2 G) 1).2.2.2.2.2.1 hR.ySpec).1
  have hEvalMem : logNorm2 (R.value2 G) ≤ d * logHouse (R.value2 G) := ((hHC F (R.value2 G) 1).2.2.2.2.2.1 hR.ySpec).2
  have hr0 : (0 : ℝ) < r := by linarith
  have hMapAux : logHouse R.beta ≤ (2 * q + 2) * h := by
    have h1 : logHouse R.beta ≤ (logHouse (R.value2 G) - logNorm2 (R.value2 G) / d) / r + d * L := hR.betaLogLe2
    have h2 : (logHouse (R.value2 G) - logNorm2 (R.value2 G) / d) / r ≤ logHouse (R.value2 G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ logNorm2 (R.value2 G) / d := div_nonneg hNBound (by positivity)
      nlinarith
    linarith
  have hKey5 : logHouse (R.value2 G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : logHouse (R.value2 G * R.zeta ^ r) ≤ logNorm2 (R.value2 G) / d + r * L := hR.zetaLogLe
    have h2 : logNorm2 (R.value2 G) / d ≤ logHouse (R.value2 G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hBetaNe3 : R.beta ≠ 0 := by
    intro h0
    have e := hR.controlled_approx_of_same_point
    rw [h0, mul_zero] at e
    exact hR.nonzero3.1 (Int.cast_eq_zero.mp e.symm)
  have hZetaHeight : logHouse R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (hHC F R.zeta R.beta).2.2.2.2.1 hBetaNe3
    rw [hR.controlled_approx_of_same_point, ((hHC F 0 0).2.2.2.2.2.2.2 _).1, integerLogHeight_of_ne_zero hR.nonzero3.1] at h1
    have h2 : Real.log |(R.scaleInt : ℝ)| ≤ d * L := hR.hLogScaleLe
    have h3 := mul_le_mul_of_nonneg_left hMapAux hdNonneg
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.nonzero3.2.1) hR.ySpec e
  have hPs : logHouse (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : logHouse (∏ j, R.part j ^ ex r j) ≤ logHouse (R.value2 G) + (r : ℝ) ^ 4 * L :=
      hR.monomialBound _ (fun _ => le_rfl)
    linarith
  have hRest : logHouse R.combined_hypotheses ≤ (d * (2 * q + 2)) * h := by
    have h1 := (hHC F R.combined_hypotheses _).2.2.2.2.1 hP
    rw [show R.combined_hypotheses * ∏ j, R.part j ^ ex r j = R.intCoeff2 * R.value2 G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (hHC F (R.intCoeff2 : 𝓞 F) (R.value2 G)).1
    rw [((hHC F 0 0).2.2.2.2.2.2.2 _).1, integerLogHeight_of_ne_zero hR.nonzero3.2.1] at h2
    have h3 : Real.log |(R.intCoeff2 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.absLogLe
    have h5 := mul_le_mul_of_nonneg_left hPs hdNonneg
    linarith
  have hSlice : ∀ j, logHouse (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.monomialBound _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : logHouse (R.num ^ K' * R.auxiliary_structure_of_components) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (hHC F (R.num ^ K') R.auxiliary_structure_of_components).1
    have h2 := log_house_pow_le8 hHC R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : logHouse R.auxiliary_structure_of_components ≤ logHouse (R.value2 G) + (r : ℝ) ^ 4 * L :=
      hR.monomialBound (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have hHeightMid : logHouse R.bezoutFirst ≤ (2 * d + 1) * h := by
    have h1 : logHouse R.bezoutFirst ≤ d * logHouse R.den + cubicDegreeBound2 d * L := hR.auxLogLe
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have hHeightTop : logHouse R.bezoutSecond ≤ (4 * d + 3) * h := by
    have e : R.bezoutSecond * R.den = R.denInt + -(R.bezoutFirst * R.num) := by
      rw [← hR.exists_bounded_integral_representative]
      ring
    have h1 := (hHC F R.bezoutSecond R.den).2.2.2.2.1 hR.hDenom6
    rw [e] at h1
    have h2 := (hHC F (R.denInt : 𝓞 F) (-(R.bezoutFirst * R.num))).2.1
    rw [(hHC F (R.bezoutFirst * R.num) 0).2.2.1, ((hHC F 0 0).2.2.2.2.2.2.2 _).1,
      integerLogHeight_of_ne_zero hR.nonzero3.2.2.1] at h2
    have h3 := (hHC F R.bezoutFirst R.num).1
    have h4 : Real.log |(R.denInt : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + cubicDegreeBound2 d * L := hR.denIntLogLe
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.gcdLogLe
    have hm0 : 0 ≤ logHouse (R.bezoutFirst * R.num) := (hHC F (R.bezoutFirst * R.num) 1).2.2.2.1
    have hLogNonneg : 0 ≤ Real.log |(R.denInt : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.nonzero3.2.2.1)
    have h6 := max_le_add_of_nonneg hLogNonneg hm0
    have h7 := mul_le_mul_of_nonneg_left hden hdNonneg
    linarith
  have hqAux : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have hqBound : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, logHouse y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      logHouse y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc hhNonneg2)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hden (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hMapAux (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hKey5 (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hZetaHeight (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hRest (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hlead (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hHeightMid (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
    · exact bound _ _ hHeightTop (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])
  · exact bound _ _ (hSlice j) (by nlinarith only [hqAux, hqBound, hK0, hQPos3, hdR])

end ArithmeticCore.Gadget
