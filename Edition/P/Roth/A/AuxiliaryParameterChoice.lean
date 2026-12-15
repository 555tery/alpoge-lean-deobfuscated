/- Reading edition
Chooses degree and weight parameters T and E satisfying the size and counting inequalities
needed for the auxiliary construction, using a lattice count bound and arithmetic sum
estimates.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData

theorem two_mul_sum_sub_le (ν T : ℕ) :
    2 * ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ν * (ν + 1) := by
  have hν : (∑ j ∈ Finset.range (ν + 1), (ν - j)) * 2 = (ν + 1) * ν := by
    have h := Finset.sum_range_reflect (fun j => j) (ν + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have hle : ∑ j ∈ Finset.range (T + 1), (ν - j) ≤ ∑ j ∈ Finset.range (ν + 1), (ν - j) := by
    rcases le_total T ν with h | h
    · exact Finset.sum_le_sum_of_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
    · refine le_of_eq (Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega)) ?_).symm
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      omega
  nlinarith

theorem cast_mul_sub_eq (p ν j : ℕ) : ((p * ν - p * j : ℕ) : ℤ) = p * ((ν - j : ℕ) : ℤ) := by
  rcases le_total j ν with h | h
  · rw [Nat.cast_sub (Nat.mul_le_mul_left p h), Nat.cast_sub h]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left p h), Nat.sub_eq_zero_of_le h]
    simp

set_option maxHeartbeats 1000000 in
theorem auxiliary_parameters_exist (hPremise3 : WeightedMonomialCountLowerBound) : AuxiliaryParameterSelection := by
  intro a b δ ν p ha hab hcop hδ hdvd hν hp
  obtain ⟨D, hD⟩ := hdvd
  have hb : 0 < b := by omega
  have hSumNe : 0 < a * b := Nat.mul_pos ha hb
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at hD; omega)
  have habLeDelta : a * b ≤ δ := hD ▸ Nat.le_mul_of_pos_right (a * b) hD0
  have hKey9 : δ / (a * b) = D := by rw [hD, Nat.mul_div_cancel_left _ hSumNe]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ T, S T = ∑ j ∈ Finset.range (T + 1), (ν - j) := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ T, A T = (a + b) * T * (T + 1) + 2 * δ * S T :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ T, 2 * S T ≤ ν * (ν + 1) := fun T => (hS T) ▸ two_mul_sum_sub_le ν T
  have hcpos : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hcBound3 : (2 : ℝ) ≤ (a : ℝ) + b := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hδr : (0 : ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (δ * (a + b)) * (2 * ν + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx2 : x ^ 2 = δ * (a + b) * (2 * ν + 1) ^ 2 := by
    rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈x / (2 * ((a : ℝ) + b))⌉₊ := ⟨_, rfl⟩
  have htLower : x / (2 * ((a : ℝ) + b)) ≤ t := by rw [ht]; exact Nat.le_ceil _
  have hSq : (t : ℝ) < x / (2 * ((a : ℝ) + b)) + 1 := by
    rw [ht]; exact Nat.ceil_lt_add_one (by positivity)
  have htPos : 0 < t := by rw [ht]; exact Nat.ceil_pos.2 (by positivity)
  have hxLe : x ≤ 2 * ((a : ℝ) + b) * t := by
    rw [div_le_iff₀ (by positivity)] at htLower; linarith
  have hPrevLtX : 2 * ((a : ℝ) + b) * (t - 1) < x := by
    have h : (t : ℝ) - 1 < x / (2 * ((a : ℝ) + b)) := by linarith
    rw [lt_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨T, hMemT, hRange14⟩ := Finset.exists_min_image (Finset.range t)
    (fun T => (A T : ℝ) / (T + 1)) ⟨0, Finset.mem_range.2 htPos⟩
  have hTLeT : T < t := Finset.mem_range.1 hMemT
  have hInjOpt : ∀ T', T' ≤ T → A T * (T' + 1) ≤ A T' * (T + 1) := by
    intro T' hT'
    have h := hRange14 T' (Finset.mem_range.2 (by omega))
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hApprox : (A (t - 1) : ℝ) ≤ ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
    have h2 := Nat.mul_le_mul_left δ (hS2 (t - 1))
    have hn : A (t - 1) ≤ (a + b) * (t - 1) * t + δ * (ν * (ν + 1)) := by
      rw [hA, Nat.sub_add_cancel htPos]; nlinarith
    have h := (Nat.cast_le (α := ℝ)).2 hn
    push_cast [Nat.cast_sub htPos] at h
    exact h
  have key : ((a : ℝ) + b) * (t - 1) * t + δ * (ν * (ν + 1)) ≤ x * t := by
    have hK : 4 * ((a : ℝ) + b) * (δ * (ν * (ν + 1))) ≤ x ^ 2 := by
      rw [hx2]; nlinarith [mul_pos hδr hcpos]
    have hy2 : (2 * ((a : ℝ) + b) * t - x) ^ 2 ≤ (2 * ((a : ℝ) + b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hStepError : (1 : ℝ) ≤ t := by exact_mod_cast htPos
    have h4 : (0 : ℝ) < 4 * ((a : ℝ) + b) := by positivity
    refine le_of_mul_le_mul_left ?_ h4
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hStepError) (sq_nonneg (2 * ((a : ℝ) + b)))]
  have hVal2 : (A T : ℝ) / (T + 1) ≤ x := by
    have h1 := hRange14 (t - 1) (Finset.mem_range.2 (by omega))
    have hcast : ((t - 1 : ℕ) : ℝ) + 1 = t := by rw [Nat.cast_sub htPos, Nat.cast_one]; ring
    rw [hcast] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact hApprox.trans key
  have hTNegEight : 8 * T ^ 2 < δ * (2 * ν + 1) ^ 2 := by
    have hTRpow : (T : ℝ) ≤ t - 1 := by
      have h : ((T + 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast hTLeT
      push_cast at h; linarith
    have h1 : 2 * ((a : ℝ) + b) * T < x := by
      have := mul_le_mul_of_nonneg_left hTRpow (by positivity : (0 : ℝ) ≤ 2 * ((a : ℝ) + b))
      linarith
    have h2 : (2 * ((a : ℝ) + b) * T) ^ 2 < x ^ 2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    rw [hx2] at h2
    have h4 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) ≤ 4 * ((a : ℝ) + b) ^ 2 * T ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.2 hcBound3)) (sq_nonneg (T : ℝ))]
    have h5 : 8 * (T : ℝ) ^ 2 * ((a : ℝ) + b) < δ * (2 * ν + 1) ^ 2 * ((a : ℝ) + b) := by nlinarith
    have h3 : 8 * (T : ℝ) ^ 2 < δ * (2 * ν + 1) ^ 2 := lt_of_mul_lt_mul_right h5 hcpos.le
    exact_mod_cast h3
  obtain ⟨q, hq⟩ : ∃ q, q = p * A T / (2 * (T + 1)) := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (p * A T) (2 * (T + 1))
  have hCongr3 := Nat.mod_lt (p * A T) (show 0 < 2 * (T + 1) by omega)
  rw [← hq] at hdm
  have hqLower : q * (2 * (T + 1)) ≤ p * A T := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hTwoLe7 : p * A T < 2 * (T + 1) * (q + 1) := by linarith only [hdm, hCongr3]
  refine ⟨T, q + a * b + 1, ?_, ?_, ?_⟩
  ·
    by_contra h
    push_neg at h
    have h1 : ((δ + ν + 2) ^ 3) ^ 2 < (2 * δ * T) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    have h2 : δ ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (2 * ν + 1) ^ 2 ≤ (δ + ν + 2) ^ 3 := by
      have h6 : (ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      nlinarith only [h6, Nat.zero_le (ν ^ 3), Nat.zero_le (ν ^ 2), Nat.zero_le ν]
    have h4 : δ ^ 2 * (8 * T ^ 2) < δ ^ 2 * (δ * (2 * ν + 1) ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hTNegEight (pow_pos (show 0 < δ by omega) 2)
    generalize (δ + ν + 2) ^ 3 = Y at h1 h2 h3
    have h5 := Nat.mul_le_mul h2 h3
    nlinarith only [h1, h4, h5, Nat.zero_le (Y * Y)]
  ·
    rw [hKey9]
    have hPointwise : ∀ j ∈ Finset.range (T + 1), q + 2 ≤ a * b * (if p * (a + b) * j ≤ q + a * b + 1 then
        weightedExponentPairCount a b (q + a * b + 1 - p * (a + b) * j) else 0) + p * (a + b) * j := by
      intro j _
      split_ifs with h
      · have h1 := hPremise3 a b (q + a * b + 1 - p * (a + b) * j) ha hb hcop
        have h2 := Nat.sub_add_cancel h
        linarith only [h1, h2]
      · push_neg at h
        simp only [mul_zero, zero_add]
        omega
    have hsum := Finset.sum_le_sum hPointwise
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hG := Finset.sum_range_id_mul_two (T + 1)
    rw [Nat.add_sub_cancel] at hG
    have hG' := congrArg (fun y => p * (a + b) * y) hG
    have hL : ∑ j ∈ Finset.range (T + 1), p * (ν - j) * D = p * D * S T := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hL]
    rw [hA, hD] at hTwoLe7
    refine lt_of_mul_lt_mul_left (a := a * b) ?_ (Nat.zero_le _)
    linarith only [hsum, hG', hTwoLe7]
  · intro T' i hT' hCompare
    have hqUpper2 : 2 * (T' + 1) * q ≤ p * A T' := by
      have h1 : 2 * (T' + 1) * q * (T + 1) ≤ p * A T' * (T + 1) := by
        calc 2 * (T' + 1) * q * (T + 1) = (T' + 1) * (q * (2 * (T + 1))) := by ring
          _ ≤ (T' + 1) * (p * A T) := Nat.mul_le_mul_left _ hqLower
          _ = p * (A T * (T' + 1)) := by ring
          _ ≤ p * (A T' * (T + 1)) := Nat.mul_le_mul_left _ (hInjOpt T' hT')
          _ = p * A T' * (T + 1) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos T)
    rw [Finset.sum_congr rfl (fun j _ => cast_mul_sub_eq p ν j), ← Finset.mul_sum,
      ← Nat.cast_sum, ← hS] at hCompare
    have hi : (i : ℤ) ≤ ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) := by
      have h := Finset.single_le_sum (f := fun j => ((i - p * j : ℕ) : ℤ)) (fun j _ => by positivity)
        (Finset.mem_range.2 (Nat.succ_pos T'))
      simpa using h
    have hDivMul : (2 * (T' + 1) * q : ℤ) ≤ p * ((a + b) * T' * (T' + 1) + 2 * δ * S T') := by
      have h := hqUpper2
      rw [hA] at h
      exact_mod_cast h
    push_cast at hCompare
    have hiBound6 : (2 * (a * b) * i : ℤ) ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      linarith only [hCompare, hDivMul, mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℤ) ≤ (a : ℤ) * b)]
    have upperScaleNN : 2 * (a * b) * i ≤ 2 * (T' + 1) * (a * b + 1) + (δ + a * b) * T' * (T' + 1) := by
      exact_mod_cast hiBound6
    have h3 : 2 * (T' + 1) * (a * b + 1) ≤ a * b * (4 * (T' + 1)) := by
      linarith only [Nat.mul_le_mul_right (T' + 1) hSumNe]
    have h4 : (δ + a * b) * T' * (T' + 1) ≤ a * b * ((δ + 1) * T' * (T' + 1)) := by
      have h : δ + a * b ≤ a * b * (δ + 1) := by
        linarith only [Nat.mul_le_mul_right δ hSumNe]
      calc (δ + a * b) * T' * (T' + 1) = (δ + a * b) * (T' * (T' + 1)) := by ring
        _ ≤ a * b * (δ + 1) * (T' * (T' + 1)) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    have h5 : 4 * (T' + 1) + (δ + 1) * T' * (T' + 1) ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := by
      have h := Nat.mul_le_mul hT' (Nat.succ_le_succ hT')
      have h' := Nat.mul_le_mul_left (δ + 1) h
      linarith only [h', hT']
    have h6 : a * b * (2 * i) ≤ a * b * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := by
      linarith only [upperScaleNN, h3, h4, Nat.mul_le_mul_left (a * b) h5]
    have h2i : 2 * i ≤ 4 * (T + 1) + (δ + 1) * T * (T + 1) := Nat.le_of_mul_le_mul_left h6 hSumNe
    have hW : 2 * T ^ 2 ≤ δ * (ν + 1) ^ 2 := by
      have h := Nat.mul_le_mul_left δ (show (2 * ν + 1) ^ 2 ≤ 4 * (ν + 1) ^ 2 by nlinarith only [Nat.zero_le ν])
      linarith only [h, hTNegEight]
    have hTLeSq : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
    have hmid : δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) ≤ 4 * δ + 4 * (δ ^ 3 * (ν + 1) ^ 2) := by
      have e1 := Nat.mul_le_mul_left (δ ^ 2 + 5 * δ) hTLeSq
      have e2 := Nat.mul_le_mul_right (T ^ 2) (Nat.le_self_pow (n := 2) (by norm_num) δ)
      have e3 := Nat.mul_le_mul_left (δ ^ 2) hW
      linarith only [e1, e2, e3]
    have hDataZ : (δ + (ν + 1)) ^ 5 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have hExp : (δ + (ν + 1)) ^ 5 = δ ^ 5 + 5 * δ ^ 4 * (ν + 1) + 10 * (δ ^ 3 * (ν + 1) ^ 2) +
        10 * δ ^ 2 * (ν + 1) ^ 3 + 5 * δ * (ν + 1) ^ 4 + (ν + 1) ^ 5 := by ring
    have hDeltaFour : δ ≤ δ ^ 4 * (ν + 1) :=
      (Nat.le_self_pow (by norm_num) δ).trans (Nat.le_mul_of_pos_right _ (by omega))
    have auxiliaryBlockCompatibility : i * (δ - a) ≤ i * δ := Nat.mul_le_mul_left i (Nat.sub_le δ a)
    have hDeltaMulLe4 : δ * (2 * i) ≤ δ * (4 * (T + 1) + (δ + 1) * T * (T + 1)) := Nat.mul_le_mul_left δ h2i
    have hpb : a * b + 1 + i * (δ - a) ≤ p := by
      linarith only [hmid, hDeltaMulLe4, auxiliaryBlockCompatibility, habLeDelta, hDataZ, hExp, hDeltaFour,
          Nat.succ_le_of_lt hp, Nat.zero_le (δ ^ 5),
        Nat.zero_le (δ ^ 3 * (ν + 1) ^ 2),
        Nat.zero_le (10 * δ ^ 2 * (ν + 1) ^ 3), Nat.zero_le (5 * δ * (ν + 1) ^ 4), Nat.zero_le ((ν + 1) ^ 5)]
    have hii : i ≤ i * (δ - a) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    have hEstimate20 : q + a * b + 1 + i * (δ - a) ≤ q + p := by omega
    have hA' : (A T : ℝ) ≤ x * (T + 1) := by rwa [div_le_iff₀ (by positivity)] at hVal2
    have hq' : (q : ℝ) * (2 * (T + 1)) ≤ p * A T := by exact_mod_cast hqLower
    have hEvalQ2 : (q : ℝ) ≤ p * x / 2 := by
      have h := mul_le_mul_of_nonneg_left hA' (by positivity : (0 : ℝ) ≤ p)
      nlinarith only [h, hq', (by positivity : (0 : ℝ) < T + 1)]
    calc ((q + a * b + 1 + i * (δ - a) : ℕ) : ℝ) ≤ ((q + p : ℕ) : ℝ) := by exact_mod_cast hEstimate20
      _ = q + p := by push_cast; ring
      _ ≤ p * x / 2 + p := by linarith
      _ = p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) := by rw [hx]; ring

end ArithmeticCore.Roth2.MonicPolynomialData
