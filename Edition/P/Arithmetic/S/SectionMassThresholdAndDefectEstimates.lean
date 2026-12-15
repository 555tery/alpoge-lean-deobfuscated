/- Reading edition
Combines bounds for logarithmic rounding, monotone length thresholds, and factorial growth
of section mass defects to derive the section mass inequality.
-/

import P.Arithmetic.R.RelativeHeightInequalityAndDescent

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem ceil_div_mul_bounds2 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem step_bounds (d : HeightSetup F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.logScale5 ∧ d.logScale5 ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with hxDef
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hTwoLeExp : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hExpAddOne : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold HeightSetup.logScale5 HeightSetup.scale_transfer_props
  rw [← hxDef]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans hExpAddOne)
      _ = x + 1 := Real.log_exp _

private def lengthOrZero (d : HeightSetup F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem sum_fin_lt_eq_sum_range2 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_lengths_lt_eq_sum_range (d : HeightSetup F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, lengthOrZero d i := by
  rw [← sum_fin_lt_eq_sum_range2 (lengthOrZero d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [lengthOrZero, k.2]

private theorem size_mul_log_scale_bounds_before (d : HeightSetup F s r) (hl : 0 < d.logScale5) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logScale5 ∧
      (d.size j i : ℝ) * d.logScale5 ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logScale5 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold HeightSetup.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact ceil_div_mul_bounds2 (add_nonneg (hL _).le hN) hl

private theorem size_mul_log_scale_bounds_after (d : HeightSetup F s r) (hl : 0 < d.logScale5) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logScale5 ∧
      (d.size j i : ℝ) * d.logScale5 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logScale5 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold HeightSetup.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact ceil_div_mul_bounds2 hN hl

private theorem size_mul_le (d : HeightSetup F s r) (hl : 0 < d.logScale5) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.logScale5 ≤
      (if i.val < j then lengthOrZero d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.logScale5) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (size_mul_log_scale_bounds_before d hl hL    i hij his).2
    simp only [ite_eq_left hij, lengthOrZero, dite_eq_left his]
    linarith
  · have := (size_mul_log_scale_bounds_after d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem card_lengths_lt_le_of_ge (d : HeightSetup F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra hkm2
        exact absurd (h.trans (hmono (not_lt.mp hkm2))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem succ_le_card_lengths_lt_of_lt (d : HeightSetup F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem length_ge_threshold_of_first_le (d : HeightSetup F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := succ_le_card_lengths_lt_of_lt d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem length_lt_threshold_or_zero (d : HeightSetup F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := card_lengths_lt_le_of_ge d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem section_mass_defect_succ_le (d : HeightSetup F s r) (j : ℕ) : d.sectionMassDefect (j + 1) ≤ d.sectionMassDefect j := by
  conv_rhs => rw [HeightSetup.sectionMassDefect]
  split_ifs with h
  · rw [HeightSetup.sectionMassDefect, ite_eq_left (by omega)]
  · omega

private theorem section_mass_defect_pred (d : HeightSetup F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.sectionMassDefect (j - 1) = d.sectionMassDefect j + (2 * d.sectionMassDefect j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, HeightSetup.sectionMassDefect, ite_eq_right (by omega)]

private theorem defect_factorial_bound_shift_six (d : HeightSetup F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.sectionMassDefect j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.sectionMassDefect (j + 0) = d.y := by rw [HeightSetup.sectionMassDefect, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have hMassDefectRec : d.sectionMassDefect j = d.sectionMassDefect (j + 1) + (2 * d.sectionMassDefect (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [HeightSetup.sectionMassDefect, ite_eq_right (by omega)]
    have hz : d.sectionMassDefect j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.sectionMassDefect (j + 1) + 6 * (d.K + 1)) := by
      rw [hMassDefectRec]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.sectionMassDefect j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.sectionMassDefect (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.sectionMassDefect (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem six_mul_shifted_defect_le (d : HeightSetup F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.sectionMassDefect j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := defect_factorial_bound_shift_six d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.sectionMassDefect j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.sectionMassDefect j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem fieldHeightConstant_nonneg3 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold fieldConstant2
  positivity

private theorem one_le_height2 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ parameterHeight c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold parameterHeight
  linarith

private theorem sixth_power_le_level_two_bound (hF : GrowthIterationProperties) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ importedProjectiveLevelBound 0 2 g := by
  have h := ((hF 0).2.2 (baseGrowth 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = baseGrowth 0 g := by simp only [baseGrowth]; ring

private theorem section_mass_error_le_budget {T y K J l N2 sizeCeiling n j fieldFactor G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * fieldFactor) (hN2 : 0 ≤ N2) (hN2Le4 : N2 ≤ sizeCeiling) (hPos19 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (hnNonneg : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (hOff2 : 3 * K * T * sizeCeiling + 3 * K * T + T * sizeCeiling ≤ 7 * P) (hMapProperty : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (hGLeJ : G ≤ J) (hGFeLe : G * fieldFactor ≤ J) (hfe : 0 ≤ fieldFactor) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hMapProperty
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn hnNonneg (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have hLinearBound : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right hLinearBound hc0
  have e1 : K * T * N2 ≤ K * T * sizeCeiling := mul_le_mul_of_nonneg_left hN2Le4 (by positivity)
  have e2 : T * N2 ≤ T * sizeCeiling := mul_le_mul_of_nonneg_left hN2Le4 (by linarith)
  have hMulRightLe : T * (n + 1) ^ 2 * fieldFactor ≤ P * fieldFactor := mul_le_mul_of_nonneg_right hMapProperty hfe
  have hThousandMul : 1000 * P * fieldFactor ≤ G * fieldFactor := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem section_mass_recursive_case {T y D K J R Γ SL U Q weights5 E c n j prevLevel matchesActivity : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hSizePos2 : 0 ≤ R) (hR : R ≤ 2 * K * J) (hTwoKJLe : 2 * K * J ≤ prevLevel)
    (hSLLe : SL ≤ j * prevLevel) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hMatLe : weights5 ≤ Q + U)
    (hPrevLe2 : prevLevel ≤ matchesActivity) (hDLtT : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hIndexJ : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + weights5 + y * matchesActivity - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * matchesActivity) := by
  have hAuxNonneg : 0 ≤ prevLevel := le_trans (by positivity) hTwoKJLe
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have hYUBound : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have hEProdNonneg : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have hAux12 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hSizePos2
  have hRMulLe : (2 * y + 1) * R ≤ (2 * y + 1) * prevLevel :=
      mul_le_mul_of_nonneg_left (hR.trans hTwoKJLe) (by linarith)
  have hScaledBound8 : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * prevLevel) := mul_le_mul_of_nonneg_left hSLLe (by linarith)
  have hPowFiveLeEight : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * prevLevel ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * matchesActivity :=
          mul_le_mul_of_nonneg_left hPrevLe2 (by positivity)
  have hjMulLe : j * prevLevel ≤ K * prevLevel := mul_le_mul_of_nonneg_right hj hAuxNonneg
  have hMulLe71 : (K + 1) * (2 * K * J) ≤ (K + 1) * prevLevel := mul_le_mul_of_nonneg_left hTwoKJLe (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) hIndexJ
  linarith

private theorem section_mass_cost_le_quadratic {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem section_mass_initial_case {T y D K J R Γ SL U Q weights5 E c n j hPos25 nonnegCap k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hSizePos2 : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (hSLLe : SL ≤ K * (hPos25 + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hMatLe : weights5 ≤ Q + U)
    (hAPos7 : hPos25 ≤ nonnegCap) (hLPos3 : J ≤ k * hPos25) (hk : 1 ≤ k) (hkZLeT : k * Z ≤ T)
    (hDataZ : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (hDLtT : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hIndexJ : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + weights5 + (y + 3) * nonnegCap - T * nonnegCap) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have hwLeZ : w ≤ Z := by nlinarith
  have hZNonneg : 0 ≤ Z := hw0.trans hwLeZ
  have hZLeT : Z ≤ T := le_trans (le_mul_of_one_le_left hZNonneg hk) hkZLeT
  have hGapNonneg : 0 ≤ hPos25 := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have hYUBound : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have hEProdNonneg : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have hAux12 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hSizePos2
  have hRMulLe : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have hScaledBound8 : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (hPos25 + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left hSLLe (by linarith)
  have hPowFiveLeEight : (T - y - 3) * hPos25 ≤ (T - y - 3) * nonnegCap := mul_le_mul_of_nonneg_left hAPos7 (by nlinarith)
  have hjMulLe : 0 ≤ (T - w - k * (Z - w)) * hPos25 := mul_nonneg (by nlinarith) hGapNonneg
  have hMulLe71 : 0 ≤ (Z - w) * (k * hPos25 - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) hIndexJ
  nlinarith

theorem section_mass_inequality_from_growth : SectionMassInequalityFromGrowth := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ hSizePos2 hR hΓ
  obtain ⟨hk, hs, hr, hDAux13, hDLtT, hApproximation, hKW, -, hTLowerTen, hNatDeg2, -, -, hParamSpec4, -, -, -, -, hMin, hJRel,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have hKLeG : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have hTLeG : d.T ≤ g := hApproximation.trans hNatDeg2
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have hYBound : 6 * (d.sectionMassDefect j + 6 * (d.K + 1)) ≤ Y := by
    refine (six_mul_shifted_defect_le d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have hKMulLeT : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := hTLowerTen
  have hYLeMul : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have hMulLeT : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) hKMulLeT
  have hTwiceDefectLe : 2 * d.sectionMassDefect j + 1 ≤ d.T := by omega
  have hG := sixth_power_le_level_two_bound hF g
  generalize importedProjectiveLevelBound 0 2 g = BoundedRepresentation at hG hParamSpec4
  have hThousandPowLe : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (BoundedRepresentation : ℝ) := by exact_mod_cast hG
  have hCastNonneg : (0 : ℝ) ≤ BoundedRepresentation := Nat.cast_nonneg _
  have hfe := fieldHeightConstant_nonneg3 F
  have hh := one_le_height2 c
  have hGLeJ : (BoundedRepresentation : ℝ) ≤ d.J := by nlinarith
  have hGFeLe : (BoundedRepresentation : ℝ) * fieldConstant2 F ≤ d.J := by nlinarith
  have hJPos : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hThousandPowLe) hGLeJ
  have hTenKTPos : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos hJPos hTenKTPos).le
  obtain ⟨hLamBound, hLogBound⟩ := step_bounds d hx
  have hLogScalePos : 0 < d.logScale5 := lt_of_lt_of_le (div_pos hJPos hTenKTPos) hLamBound
  have hl : 10 * (d.K : ℝ) * d.T * d.logScale5 ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left hLogBound hTenKTPos.le
    rwa [mul_add, mul_div_cancel₀ _ hTenKTPos.ne', mul_one] at this
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hJLeKL : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := hJRel a
    rw [div_lt_iff₀ hkPos] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos hJPos hkPos) (hJRel a)
  set l := d.logScale5 with hlDef
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with hSumEq23
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with hQDef
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with hUDef2
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [hQDef, hUDef2, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have hStepBound := sum_lengths_lt_eq_sum_range d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then lengthOrZero d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => size_mul_le d hLogScalePos hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then lengthOrZero d n else 0) + cc) :=
          sum_fin_lt_eq_sum_range2 (fun n => (if n < j.val then lengthOrZero d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, hSumEq23, hStepBound, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (size_mul_log_scale_bounds_after d hLogScalePos i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have hMatLe : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hLogScalePos.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hSizeLeSum : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.sectionMassDefect j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * fieldConstant2 F) ≤ d.J := by
    have hN2Le4 : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have hKLeSucc : d.K ≤ g + 1 := by omega
    have hTLeSucc : d.T ≤ g + 1 := by omega
    have hSRLeSucc : s + r ≤ g + 1 := by omega
    have hSumSuccLe : s + r + 1 ≤ g + 1 := by omega
    have hOff2 : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hKLeSucc hTLeSucc) (Nat.pow_le_pow_left hSRLeSucc 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul hKLeSucc hTLeSucc
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul hTLeSucc (Nat.pow_le_pow_left hSRLeSucc 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have hMapProperty : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul hTLeSucc (Nat.pow_le_pow_left hSumSuccLe 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine section_mass_error_le_budget (T := d.T) (y := d.sectionMassDefect j) (K := d.K) (l := l)
        (sizeCeiling := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (BoundedRepresentation : ℝ)) rfl rfl (by positivity) hN2Le4 hLogScalePos.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast hDAux13) (by exact_mod_cast hTwiceDefectLe) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ hThousandPowLe hGLeJ hGFeLe hfe
    · exact_mod_cast hOff2
    · exact_mod_cast hMapProperty
  have hCastSub : ((d.T - 2 * d.sectionMassDefect j - 1 : ℕ) : ℝ) = d.T - 2 * d.sectionMassDefect j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hTwiceDefectLe]; push_cast; ring
  rw [hCastSub]
  have hDSuccLeT : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast hDLtT
  have hy0 : (0 : ℝ) ≤ d.sectionMassDefect j := Nat.cast_nonneg _
  have hTwiceDefectLeT : 2 * (d.sectionMassDefect j : ℝ) + 1 ≤ d.T := by exact_mod_cast hTwiceDefectLe
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * fieldConstant2 F := by positivity
  have hTwoLeK : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have hJLeK : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have hSqLogNonneg : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases hjFirst : j.val = d.first
  ·
    have hb : d.T * d.firstColumnSize j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.sectionMassDefect j + 3) * d.firstColumnSize j := by
      have h1 : d.firstColumnSize j ≤ ∑ i, d.size j i := by
        unfold HeightSetup.firstColumnSize; rw [dite_eq_left hs0]; exact hSizeLeSum _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have house_pow_le2 : (d.power2 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.sectionMassDefect j + 3) * ((d.firstColumnSize j : ℝ) * l) - d.T * ((d.firstColumnSize j : ℝ) * l) := by
      rw [HeightSetup.power2, ite_eq_left hjFirst, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hAPos7 : d.L ⟨0, hs⟩ ≤ (d.firstColumnSize j : ℝ) * l := by
      unfold HeightSetup.firstColumnSize; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (size_mul_log_scale_bounds_before d hLogScalePos hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, hSqLogNonneg]
    have hSLLe : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have hLPos3 := hL ⟨0, hs⟩
      have hKJNonneg : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [hSumEq23, hStepBound]
      calc ∑ n ∈ Finset.range j.val, lengthOrZero d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold lengthOrZero; rw [dite_eq_left hns]
            rcases length_lt_threshold_or_zero d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right hJLeK (by positivity)
    have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkZLeT : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast hKMulLeT
    have hYBoundReal : 6 * ((d.sectionMassDefect j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast hYBound
    have key := section_mass_initial_case hΓ hSizePos2 hR hSLLe hQ hU hMatLe hAPos7 (hJLeKL _) hOneLeK hkZLeT
      (section_mass_cost_le_quadratic hy0 hTwoLeK hYBoundReal) hDSuccLeT hy0 hE hTwoLeK hB hJPos.le
    rw [← house_pow_le2] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm hjFirst)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have hPredLtSR : j.val - 1 < s + r := by omega
    have hPredLtS : j.val - 1 < s := by omega
    have hlast : d.previousColumnSize j = d.size j ⟨j.val - 1, hPredLtSR⟩ := by
      unfold HeightSetup.previousColumnSize; rw [dite_eq_left hPredLtSR]
    have hPrevYBound : 6 * (d.sectionMassDefect (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (six_mul_shifted_defect_le d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have hPrevAux := section_mass_defect_pred d hj1 hjs
    have hb : d.sectionMassDefect (j.val - 1) * d.previousColumnSize j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.sectionMassDefect j * d.previousColumnSize j := by
      have h1 : d.sectionMassDefect (j.val - 1) ≤ d.T := by omega
      have h2 : d.previousColumnSize j ≤ ∑ i, d.size j i := by rw [hlast]; exact hSizeLeSum _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have house_pow_le2 : (d.power2 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.sectionMassDefect j * ((d.previousColumnSize j : ℝ) * l) - (d.sectionMassDefect j +
            ((2 * d.sectionMassDefect j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.previousColumnSize j : ℝ) * l) := by
      rw [HeightSetup.power2, ite_eq_right hjFirst, Nat.cast_sub hb, hPrevAux]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hTwoKJLe : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, hPredLtS⟩ :=
      length_ge_threshold_of_first_le d hmono _ (by show d.first ≤ j.val - 1; omega)
    have hPrevLe2 : d.L ⟨j.val - 1, hPredLtS⟩ ≤ (d.previousColumnSize j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, hPredLtS⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, hPredLtSR⟩ : ℝ) * l :=
        (size_mul_log_scale_bounds_before d hLogScalePos hL (j := j.val) ⟨j.val - 1, hPredLtSR⟩ (by show j.val - 1 < j.val; omega)
          hPredLtS).1
      linarith only [h0, hSqLogNonneg]
    have hSLLe : SL ≤ j.val * d.L ⟨j.val - 1, hPredLtS⟩ := by
      rw [hSumEq23, hStepBound]
      calc ∑ n ∈ Finset.range j.val, lengthOrZero d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, hPredLtS⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold lengthOrZero; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, hPredLtS⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := section_mass_recursive_case hΓ hSizePos2 hR hTwoKJLe hSLLe hQ hU hMatLe hPrevLe2 hDSuccLeT hy0 hTwiceDefectLeT hE
        (Nat.cast_nonneg _) hJLeK hTwoLeK hB
      hJPos.le
    rw [← house_pow_le2] at key
    exact key

end ArithmeticCore.FixedDegree2
