/- Reading edition
Combines square-root growth bounds, exponential-tail estimates, and positive-integer
height inequalities to verify the step-approximation specification for the constructed
scale parameters.
-/

import P.ExplicitBounds.C.CanonicalScaleNumericalBounds
import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles
import P.ExplicitBounds.C.CoordinateTranslationTheorems
import P.ExplicitBounds.E.ExplicitBoundStatementBundles

open scoped NNReal
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private theorem two_add_sqrt_linear_le_div {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (hLamLowerBound : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have hOneLeT4 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have hPowLower5 : 0 ≤ t ^ b := by positivity
  have hOneLeTPow : 1 ≤ t ^ (b + 16) := one_le_pow₀ hOneLeT4
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hOneLeT4 (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have hScaledSqLeLamSq : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul hLamLowerBound hLamLowerBound hPowLower5 (hPowLower5.trans hLamLowerBound)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := hPowLower5.trans hLamLowerBound; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact hScaledSqLeLamSq⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ hOneLeT4 (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem one_add_lam_sqrt_div_le {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (hLamLowerBound : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem two_mul_add_sqrt_quad_le_mul {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem mul_exp_le_rpow_neg_half2 {t J H x : ℝ} (ht : 4000 ≤ t) (hIndexJ : 1 ≤ J)
    (hExpNegLeInv2 : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num)
  linarith

private theorem height_nat_le_rpow {u : ℕ} {J : ℝ} (hIndexJ : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hIndexJ (by norm_num)

namespace CanonicalScaleConditions
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {S : PrimeFrameData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem params_step_approx_spec (h : CanonicalScaleConditions S b C J t Q) :
    (canonicalParameters S b J t Q).hasPositiveShearFamily := by
  obtain ⟨-, -, hStepLe, -, truncatedSupportFiber, -, -, hEnergy, -⟩ := CoordinateTranslation.coordinate_translation_results
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPackProp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hScaleRep,
    -⟩ := TowerApproximation2.general_approximation_statements
  obtain ⟨-, -, -, -, -, -, -, hRateBound, -, -, -, -, hSizeBound5, -⟩ := height_prime_laws_hold
  have hN := h.numerical_bounds
  obtain ⟨hInitialBound, -, -, -, hExpNegLeInv2⟩ := h.bounds2
  set K := canonicalParameters S b J t Q
  have hHundredLeQ : (100 : ℝ) ≤ Q := hN.hundred_le_q_real
  have hOneLeQ : (1 : ℝ) ≤ Q := by linarith
  have hQPow60 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have hQPowLeT : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ hOneLeQ hi).trans h.t_lower_bound
  have hOneLeT4 : (1 : ℝ) ≤ t := by linarith
  have hKkEqQPow : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, canonicalParameters]
  have hKkLeT : (K.k : ℝ) ≤ t := hKkEqQPow ▸ hQPowLeT 122 (by norm_num)
  have hTwoLeKk : 2 ≤ K.k := hN.nodes.1
  have hKPos : 0 < K.k := by omega
  have hOneLeK : (1 : ℝ) ≤ K.k := by exact_mod_cast hKPos
  have hJ1 : (1 : ℝ) ≤ J := hN.eventually_one_le_J
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have hLamLowerBound : t ^ b ≤ K.lambdaScale := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.levelLambdaDivPow 60 = K.lambdaScale / (Q : ℝ) ^ 60 := rfl
  have hEightMulQPowLeT : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [hQPowLeT 61 (by norm_num)]
  have hSqrtAddLe : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.levelLambdaDivPow 60 :=
    hE ▸ two_add_sqrt_linear_le_div h.hundred_le_lam.hbLarge (one_le_pow₀ hOneLeQ) hEightMulQPowLeT hLamLowerBound hρ
  have hSumLeDouble : K.levelLambdaDivPow 60 + 1 + K.lambdaScale * √(n / K.k) ≤ 2 * K.levelLambdaDivPow 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.n_le_q_real
      have hQPow120 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [hKkEqQPow, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have hPowLower5 : t ≤ t ^ b := le_self_pow₀ hOneLeT4 (by have := h.hundred_le_lam.hbLarge; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.lambdaScale := by linarith
    have := one_add_lam_sqrt_div_le hQPow60 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y hRep
  have hfin : A.isFiniteBasic y := hRep.rep.1.1
  obtain ⟨F⟩ := hStepLe Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 hRep.hCoordFamily
    hRep.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) hKPos hfin hRep.hCardBound4.1
  have hPrelimValid : ∀ u : ℕ, F.IsAdmissiblePair ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hRep.sum_le.trans ((hQPowLeT 28 (by norm_num)).trans (le_self_pow₀ hOneLeT4 (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    CoordinateTranslation.fiber_transfer F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.hundred_le_lam h.n_pos2 hRep.ne hRep.hCoordFamily.1 hfin
      hRep.rep.2 hsum hRep.interlacingTails ⟨hKPos, hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))⟩
      (hKkLeT.trans (le_self_pow₀ hOneLeT4 (by norm_num))) hρ hRep.hCardBound4.2 (hPrelimValid u) (height_nat_le_rpow hJ1 hu)
  refine ⟨fun u => F.fiber2 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have hDiffLeNegSq : z γ - z α ≤ -t ^ 2 := by
      have := hRep.importedHeightGapProof
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := mul_exp_le_rpow_neg_half2 hInitialBound hJ1 hExpNegLeInv2 hKkLeT hDiffLeNegSq
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := truncatedSupportFiber F S ((u : ℤ), 1) hfin (hPrelimValid u)
    have hScaledRep := hScaleRep S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast hKPos.ne' : (K.k : ℝ≥0) ≠ 0)] at hScaledRep
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine hPackProp S _ _ _ _ _ _ _ _ _ hScaledRep ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left hSumLeDouble (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, hTauNonneg, hTauBound, hFNextWeight⟩ := hEnergy F S hfin hTwoLeKk fun v => by omega
    have hFBound : F.degreeBudget3 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have hTauEstimate := hSizeBound5 S τ₀ (J ^ (3 / 2 : ℝ)) 1 hTauNonneg one_pos fun s          => (hTauBound s).trans hFBound
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.hundred_le_lam.hJLarge]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : norm2 (F.fiber2 (0, 1)).center2 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := FourPointHeights.norm_truncation_le (truncatedSupportFiber F S (0, 1) hfin (hPrelimValid 0)).2.1
      push_cast at this
      linarith
    refine hRateBound S _ _ _ _ hTauEstimate hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hValPow : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hFNextWeight q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hValPow, NNReal.coe_natCast] at hs
      exact hs.trans (two_mul_add_sqrt_quad_le_mul (Nat.one_le_cast.2 hm) hOneLeK hX                     (Nat.cast_nonneg
          _) hq hSqrtAddLe)

end CanonicalScaleConditions

end ArithBounds.InfiniteDepthScaling
