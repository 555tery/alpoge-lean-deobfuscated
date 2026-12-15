/- Reading edition
Rewrites fractional powers J^(k/20) as powers of J^(1/20), bounds spanning rank by a
field-degree constant, and verifies the Frobenius parameter bounds from admissible
inequalities.
-/

import P.NumberFields.P.ProofStepStatementRegistry

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

open NumberField Module

private theorem rpow_div_twenty_eq_pow {J : ℝ} (hIndexJ : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hIndexJ]
  congr 1
  ring

private theorem spanning_rank_le_field_bound (F : Type) [Field F] [NumberField F] (Ω : BoundedIntegralSpanningFamily F) :
    Ω.r ≤ dual_core_variant F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem frobenius_parameter_bounds : houseConsequenceStatement := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hLamEq, -, hResidualEq, hNumEq, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.hundred_le_lam.twenty_le_b
  have htLower2 : 11 * (n : ℝ) + 20 ≤ t := h.hundred_le_lam.t_lower_bound.2.1
  have ht20 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hJ20 : (20 : ℝ) ≤ J := h.hundred_le_lam.powerBound3
  have hJPos : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.hundred_le_lam.t_pow_le_j
  have hLamEq2 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hLamEq]
  have hLamLower : t ^ b ≤ (S.lam : ℝ) := by rw [hLamEq2, h.num.lam]; exact Nat.le_ceil _
  have hLamLeTPowSucc : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hLamEq2, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) ht1]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hRpowEq (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, rpow_div_twenty_eq_pow hJPos.le]
  have hJEq : J = c ^ 20 := by
    rw [← hRpowEq 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJEq]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hC2Ge : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht20 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hResUpper : (S.depth5 : ℝ) ≤ c ^ 5 := by
    rw [hResidualEq, h.num.depth5, ← hRpowEq 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hResLower : c ^ 4 ≤ (S.depth5 : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hRpowEq 5 (1 / 4) (by norm_num), ← h.num.depth5, ← hResidualEq, hRpowEq 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hCostUpper : S.sizeLogCost ≤ c ^ 12 := by
    have hsq : (S.depth5 : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hResUpper 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [IntervalDimensionModel.sizeLogCost, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hC2Ge (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hCostNonneg : 0 ≤ S.sizeLogCost := by rw [IntervalDimensionModel.sizeLogCost, hc₀]; positivity
  have hCostJ3 : S.sizeLogCost ≤ J ^ 3 := by
    rw [hJEq, ← pow_mul]
    exact hCostUpper.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hResJ : (S.depth5 : ℝ) ≤ J := by
    rw [hJEq]; exact hResUpper.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.Q_lower_bound.2.1
  have hRUpper (r : ℕ) (hr : r ≤ 40 * n * dual_core_variant A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQVPos : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.Q_lower_bound.1; omega))
      (by have := h.par.Q_lower_bound.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1 hb).trans hLamLower, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    htLower2⟩
  ·
    rw [hRpowEq 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hLamLeTPowSucc (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJPos).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.hundred_le_lam.hLogLe46
    rw [Real.exp_neg]
    exact inv_anti₀ hJPos hle
  ·
    simpa using hRUpper 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQVPos
      _ ≤ U := hRUpper G.r G.r_le
  ·
    exact (spanning_rank_le_field_bound A.F Ω).trans h.par.degree.1
  ·
    rw [hRpowEq 12 (3 / 5) (by norm_num)]
    exact hCostUpper
  ·
    rw [IntervalDimensionModel.levelBounds3, hNumEq, hη, h.num.Db, h.num.η]
    positivity
  ·
    rw [IntervalDimensionModel.levelBounds3, hNumEq, hη, h.num.Db, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [IntervalDimensionModel.translateWitt, hη, h.num.η]
    have hJLower2 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ ht1 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left ht20 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.depth5 : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.depth5 : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJPos (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : logRootDiscriminant A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hFieldTermNonneg : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.Q_lower_bound.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n
      · nlinarith
      · linarith
    have hJPow8 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hJ20 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hRpowEq 4 (1 / 5) (by norm_num)]
    exact hResLower
  ·
    rw [hRpowEq 5 (1 / 4) (by norm_num)]
    exact hResUpper

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
