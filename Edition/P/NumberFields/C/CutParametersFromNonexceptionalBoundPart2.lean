/- Reading edition
Packages weight, range, probability, height and slope constraints into a cut parameter
structure and shows a nonexceptional bound yields admissible cut parameters with K = 8U⁶
and k = 2 + 4U⁶.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace

namespace CutParameterBounds
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
structure CutParameters (L : LiftParameters A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.depth5 ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤ Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  piBound2 : 2 * L.N * Real.exp (n * L.S.logP2 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.transferCost ∧ L.h ≤ L.top ∧ (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.transferCost + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * evaluationError L.S.c₀ (K + 2) L.ρ (K + 2) + (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * degreeLogConstant A.F ≤ L.h ∧
    k * L.top + boxErrorTerm L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.Db ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  levelBounds3 : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η + ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.levelBounds3 ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  hPointwiseEstimate4 : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤ k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧ r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
theorem parameter_estimates2 (h : L.ParameterConditions) : CutParameters L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, hParameterCond, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩, ⟨sz, -, H1, x⟩, ⟨-, dl, Db, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have hHundredMulPowLe : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ hOneLeU hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ hOneLeU
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have hCastTwoAddFourMulPow : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have hFourMulMAddOneLe : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [hHundredMulPowLe (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (hFourMulMAddOneLe.trans (pow_le_pow_right₀ hOneLeU hi))
  have hLamPos : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have hOneLeLam : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have hXLeJ : L.x ≤ L.J := le_trans (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have hOneLeJ : 1 ≤ L.J := by linarith
  have hMRhoLeWidth : m * L.ρ ≤ L.S.depth5 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMRhoLeWidthReal : (m : ℝ) * L.ρ ≤ L.S.depth5 := by exact_mod_cast hMRhoLeWidth
  have hHundredLePowMulLam : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [hHundredMulPowLe (show 0 < 9 by norm_num)]) (le_mul_of_one_le_right (by positivity) hOneLeLam)
  have hFourLeRho : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have hRhoLeTwicePowMulLam : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
  have c0 := L.S.additionLawsExistIff.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.depth5 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMRhoLeWidthReal 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.depth5 → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have hCoeffMulWidthCubeNonneg : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
  have hLogBounds : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hOneLeMRho : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hJLeH : L.J ≤ L.h := by
    rw [LiftParameters.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ hOneLeU (show 3 ≤ 30 by norm_num)).trans lam).trans
      (le_self_pow₀ hOneLeLam two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftParameters.top, LiftParameters.h]; field_simp
  have transferCost : L.transferCost = (L.U : ℝ) ^ 2 * L.h := by rw [LiftParameters.transferCost, LiftParameters.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have hTopNonneg : 0 ≤ L.top := h0.trans hT
  have hPowMulJLeMuOne : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeJ two_ne_zero) (by positivity)) l₃
  have hMuOneNonneg : 0 ≤ L.μ₁ := le_trans (by positivity) hPowMulJLeMuOne
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hLamEqPowMulEps : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftParameters.ε]; field_simp
  have hPowLeEps : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hLamEqPowMulEps, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t := fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hHundredMulPowLe hij) t0)
  have hEpsLeUMulEps : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le hOneLeU
  refine ⟨⟨by rw [hCastTwoAddFourMulPow, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast hFourLeRho⟩,
    ⟨hm ▸ hMRhoLeWidth, ?_, ex, by linarith, hXLeJ⟩, ?_, ⟨h0, transferCost ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r hRNonneg r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ hOneLeU (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hHundredMulPowLe (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left (le_abs_self D) L.S.kappa_nonneg3).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _) (by positivity))).trans_eq
      (by rw [LiftParameters.top]; ring)
    have a₂ : c * L.transferCost ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (transferCost ▸ by positivity)).trans_eq (by rw [transferCost]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, evaluationError]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14) (mul_nonneg (by linarith) (hLogBounds (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hOneLeWidth)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((hLogBounds (by linarith)).2.trans (by linarith)) (hLogBounds (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (hLogBounds (by linarith)).1 ((hLogBounds (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [hHundredMulPowLe (show 0 < 14 by norm_num)]) hMRhoLeWidthReal (by positivity) (by positivity)))
    have t₃ := w hCoeffMulWidthCubeNonneg (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * degreeLogConstant A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) hRhoLeTwicePowMulLam (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeU (by norm_num)) (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [LiftParameters.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, boxErrorTerm, hCastTwoAddFourMulPow]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeMRho
    have t := term (i := 60) (hLogBounds one').1 ((hLogBounds one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ hOneLeU (show 7 ≤ 60 by norm_num)]) hMRhoLeWidthReal (by positivity) (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [hHundredMulPowLe (show 6 < 14 by norm_num), one 6]) hTopNonneg
    linarith
  · rw [hCastTwoAddFourMulPow]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [hHundredMulPowLe (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) Db
  · exact mul_le_mul_of_nonneg_right (by linarith [hHundredMulPowLe (show 0 < 32 by norm_num)]) hTopNonneg
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right hMRhoLeWidthReal (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.inv_sq_pos.le)
    have a₂ := mul_le_mul_of_nonneg_right hFourMulMAddOneLe (zero_le_one.trans hOneLeJ)
    have a₃ := w (zero_le_one.trans hOneLeJ) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans hOneLeJ) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.levelBounds3 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w hMuOneNonneg (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans hOneLeU) hMuOneNonneg]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.inv_sq_pos.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity)) (mul_nonneg (by positivity) L.S.kappa_nonneg3) (by positivity)
        _ = _ := by rw [hLamEqPowMulEps]; ring⟩
    rw [eK, hCastTwoAddFourMulPow, ← hε]
    linarith [pow_le_pow_right₀ hOneLeU (show 7 ≤ 25 by norm_num), mul_nonneg (pow_nonneg (zero_le_one.trans hOneLeU) 6) ε0.le]
  · rw [← hε]
    have hLamSqNonneg := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) hRNonneg two_ne_zero).1 (by linarith)
    have hScaledKBound := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans hOneLeU)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ hRNonneg (by positivity) two_ne_zero).1 (by
      have := w hLamSqNonneg (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans hOneLeU) hLamSqNonneg])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left hLamPos.le hOneLeU],
      (div_le_div_of_nonneg_left hLamSqNonneg (by norm_num) U).trans (by linarith), ?_⟩
    rw [LiftParameters.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans hScaledKBound) (zero_le_one.trans hOneLeJ),
      mul_nonneg (mul_nonneg (zero_le_one.trans hOneLeU) hLamSqNonneg) (zero_le_one.trans hOneLeJ)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hLamEqPowMulEps]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [hLamEqPowMulEps]; field_simp
    rw [q₁, q₃, eK, ← hε, hLamEqPowMulEps]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans hOneLeU) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ hOneLeU (show 7 ≤ 25 by norm_num)]
end CutParameterBounds

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
