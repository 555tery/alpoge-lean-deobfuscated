/- Reading edition
Combines positivity and coprimality of an auxiliary pair with a filtered radical bound and
a logarithmic estimate to derive a counting bound.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData Finset

private theorem aux_pair_pos_coprime {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : discriminantForm A B ≠ 0) :
    0 < (normalizedAbcPair A B).1 ∧ 0 < (normalizedAbcPair A B).2 ∧
      (normalizedAbcPair A B).1.Coprime (normalizedAbcPair A B).2 := by
  have hgPos : 0 < discriminantTermGcd A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((discriminantTermGcd A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have hWitness : ((discriminantTermGcd A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : reducedCubicTerm A B * discriminantTermGcd A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : reducedSquareTerm A B * discriminantTermGcd A B = 27 * B ^ 2 := Int.ediv_mul_cancel hWitness
  have hw' : reducedDiscriminant A B * discriminantTermGcd A B = discriminantForm A B := by
    rw [reducedDiscriminant, add_mul, hu', hv', discriminantForm]
  have hu0 : reducedCubicTerm A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have hNz2 : reducedSquareTerm A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : reducedDiscriminant A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (reducedCubicTerm A B).natAbs = 4 * A.natAbs ^ 3 / discriminantTermGcd A B := by
    refine (Nat.div_eq_of_eq_mul_left hgPos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (reducedSquareTerm A B).natAbs = 27 * B.natAbs ^ 2 / discriminantTermGcd A B := by
    refine (Nat.div_eq_of_eq_mul_left hgPos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (reducedCubicTerm A B) (reducedSquareTerm A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd hgPos
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (reducedDiscriminant A B) (reducedCubicTerm A B) :=
    ⟨y, x - y, by rw [reducedDiscriminant]; linear_combination hxy⟩
  have hvw : IsCoprime (reducedSquareTerm A B) (reducedDiscriminant A B) :=
    ⟨y - x, x, by rw [reducedDiscriminant]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold normalizedAbcPair
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr hNz2, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr hNz2, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem one_le_natural_radical3 (m : ℕ) : 1 ≤ abcRadical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem one_le_filtered_radical (A B : ℤ) : 1 ≤ omittedCommonPrimeProduct A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem mul_neg_sixth_le_five_sixths {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (hcHAux : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have hHNonneg : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hSixAux : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) hHNonneg.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have hInverse3 : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add hHNonneg]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, hInverse3]; ring

private theorem filtered_radical_le_const_mul_pow_nine (hPR : HeightScaledAbcRadicalBound) {K : ℕ → ℕ} (hK : AbcPairSumBound K)
    {X Z : ℝ} (hX : 1 ≤ X) (hDataZ : 1 ≤ Z) {A B : ℤ} (h : IsLargeHeightConductorPair X Z A B) :
    (omittedCommonPrimeProduct A B : ℝ) ≤ twoThreePowerFactor * abcPairSizeConstant K * X ^ 9 := by
  obtain ⟨hReductionBound, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := aux_pair_pos_coprime hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B hReductionBound hA hB hD
  set a := (normalizedAbcPair A B).1
  set b := (normalizedAbcPair A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with hcDef
  set R : ℝ := (twoThreePowerFactor : ℝ)
  have hR : 1 ≤ R := by simp [R, twoThreePowerFactor]
  have hOneLeH : 1 ≤ (coefficientHeight A B : ℝ) := hDataZ.trans hH
  have hr : 1 ≤ (abcRadical (a * b * (a + b)) : ℝ) := by exact_mod_cast one_le_natural_radical3 _
  have hs : 1 ≤ (omittedCommonPrimeProduct A B : ℝ) := by exact_mod_cast one_le_filtered_radical A B
  have hc : 0 < c := by rw [hcDef]; exact_mod_cast Nat.add_pos_left ha b
  have hcHAux : c ≤ 31 * coefficientHeight A B := by rw [hcDef]; exact_mod_cast h2
  have hPowBound8 : 0 ≤ (coefficientHeight A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (abcRadical (a * b * (a + b)) : ℝ) * omittedCommonPrimeProduct A B ≤
      R * X * (c * (coefficientHeight A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have hMemRadical : (abcRadical (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (abcRadical (a * b * (a + b)) : ℝ) ≤ (abcRadical (a * b * (a + b)) : ℝ) * omittedCommonPrimeProduct A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (coefficientHeight A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (mul_neg_sixth_le_five_sixths hc hOneLeH hcHAux) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have hConstLe : c ≤ abcPairSizeConstant K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab hMemRadical
      _ = ((K 34 ^ 7 * (31 * twoThreePowerFactor) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ abcPairSizeConstant K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (omittedCommonPrimeProduct A B : ℝ) ≤ (abcRadical (a * b * (a + b)) : ℝ) * omittedCommonPrimeProduct A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (coefficientHeight A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (abcPairSizeConstant K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeH (by norm_num)
    _ = R * abcPairSizeConstant K * X ^ 9 := by ring

private theorem log_floor_pow_nine_le_rpow {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hsEq2
  have hε : 0 < ε := by positivity
  have hXZero : 0 < X := one_pos.trans_le hX
  have hXPow2 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hRestriction2 : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have hFloor : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hRestriction2
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have hlog : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hLogXLe : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div hXZero.le hε
    rwa [hsEq2, div_div_eq_mul_div, div_one, mul_comm, ← hsEq2] at h
  have hLogP : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hXPow2 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem derive_radical_count_bound : LargeHeightFromFixedProductCounts := by
  intro hPR K C hK hT n X Z hX hDataZ S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hsEq2
  set P : ℝ := (twoThreePowerFactor : ℝ) * abcPairSizeConstant K with hPDef4
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (fixedPrimeProductConstant K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with hTDef2
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [twoThreePowerFactor]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have hXZero : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ omittedCommonPrimeProduct q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨one_le_filtered_radical _ _, Nat.le_floor (filtered_radical_le_const_mul_pow_nine hPR hK hX hDataZ (hS q hq))⟩
  have hFiberSum (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ omittedCommonPrimeProduct q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX hDataZ s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hT0 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hXZero.le _))
    (Real.rpow_nonneg (zero_le_one.trans hDataZ) _)
  have hExp : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add hXZero, hsEq2]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ omittedCommonPrimeProduct q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum hFiberSum
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hT0
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (log_floor_pow_nine_le_rpow hP hX n) hT0
    _ = largeHeightCountConstant K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [hExp, largeHeightCountConstant, hTDef2, hPDef4]; push_cast; ring

end ArithmeticResults.DiscriminantCounting
