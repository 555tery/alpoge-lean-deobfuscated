/- Reading edition
Under admissible parameters, bounds square-root error terms by a logarithmic power and
shows the prime error budget stays below μ, then assembles the arithmetic shear estimate
reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WindowWeightEstimateAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

namespace GenericFiberShearLocalFactorNetwork

variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

theorem sqrt_shear_errors_le_third (hK : K.Admissible6) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.invLogPow 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.invLogPow 60 / 3 := by
  obtain ⟨hKGe2, -⟩ := hK.nodes
  obtain ⟨hRankLe8, hRankBound9, -, hKCondition⟩ := hK.hCardBound4
  have hQ := hK.hundred_le_Q
  have hQPowerBound := hK.prime_pow_real_pos 60
  have hQPowerLeK : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hKGe2
  have hOneLeK17 : (1 : ℝ) ≤ K.k := (hK.one_le_lam_pow 122).trans hQPowerLeK
  have he := hK.errorBound_pos 60
  have hRhoNonneg9 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.invLogPow 60 ^ 2 := by
    have hSqrtSq := Real.sq_sqrt hRhoNonneg9
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.inv_sq_pos
  have hKAux14 := hK.eta_le_one
  have hThirdNonneg : 0 ≤ K.k * K.invLogPow 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hThirdNonneg, ?_⟩, Real.sqrt_le_iff.2 ⟨hThirdNonneg, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.invLogPow 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hLamEq : K.lam = (K.Q : ℝ) ^ 60 * K.invLogPow 60 := by
      rw [hK.Q_pow_mul_invLogPow (a := 60) (i := 0) (j := 60) rfl, ValueContext.Admissible6.invLogPow_zero]
    have hnk := hK.n_mul_kappa_le2
    rw [hLamEq] at hnk
    have hQPowerFactor : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hScaledQLeSq : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hLamSqNonneg : 0 ≤ ((K.Q : ℝ) ^ 60 * K.invLogPow 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.invLogPow 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.invLogPow 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.invLogPow 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.invLogPow 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.invLogPow 60 ^ 2 := by rw [hQPowerFactor]
        _ ≤ K.k * K.invLogPow 60 ^ 2 := by gcongr
    have hKNonneg : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.invLogPow 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.invLogPow 60 / 3) ^ 2 := by ring

theorem aux_le_mu (hK : K.Admissible6) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, hKRhoLeNat, -, -, -, -, -, hNodes⟩ := hK.nodes
  have hKRhoLe : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast hKRhoLeNat
  push_cast at hKRhoLe
  have hη := K.S.inv_sq_pos
  have hKAux14 := hK.eta_le_one
  have hD := hK.D_pos2
  have hLow3 := hK.low.2.2.1
  have hRhoProductBound := hK.levelBounds3.2.2
  have hHundredLeQPow : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.hundred_mul_pow_le_pow (i := 0) (j := 20) (by norm_num)
  have hRhoNonneg9 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.mu_nonneg
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hRankLe8, hRankBound9, -⟩ := hK.hCardBound4
      exact_mod_cast le_trans hRankBound9 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hRankLe8)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hScaledRhoDLeEtaMu : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hHundredLeQPow (mul_nonneg hRhoNonneg9 hD.le)).trans hRhoProductBound
  have hEtaMuLeMu : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hKAux14
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hIndexJ := hK.j_pos
      nlinarith
    nlinarith
  linarith

end GenericFiberShearLocalFactorNetwork

open GenericFiberShearLocalFactorNetwork in
theorem arithmetic_shear_estimate_reduction : muBoundReduction := by
  intro primeFilter _ hMoveAgreeOn fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hPowNeZero hDegreeCutoff hinj hNLeMul hSubseq
    hrep hframe hFiberEstimate4
  obtain ⟨hfin, hSubseqCondition, hD3⟩ := hSubseq
  obtain ⟨hKGe2, hKRhoLeNat, hFactorD, hNodeBound, -, hNodeAux, hNodeSpec, hNodes⟩ := hK.nodes
  have hOneLeK17 : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hKGe2
  have hDInvariant : ∀ v, A.D (g v • y) = A.D y := fun v => A.D_modularAction (g v) hfin
  obtain ⟨C⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNLeMul hOneLeK17
    fun v => ⟨hfin.modularAction (g v), FiltrationApproximation.isIntegerStep_modularAction hSubseqCondition (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hDInvariant]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hIndexJ := hK.eventually_one_le_J
  have hKSpec := hK.D_pos2
  have hLow3 := hK.low.2.2.1
  have hOneLeRho : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.rho_one_le_and_coe
  have hKRhoLe : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hKRhoLeNat
  have hKRhoZeroNonneg : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hKDMulLe : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hD3 (Nat.cast_nonneg _)).trans hFactorD
  have hKLeJ : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hRankLe8, hRankBound9, -⟩ := hK.hCardBound4
      exact_mod_cast le_trans hRankBound9 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hRankLe8)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.height C s hsN
    refine ⟨hf, hl.mono (hKRhoLeNat.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * logHouse s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hKRhoZeroNonneg hKRhoLe 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * degreeErrorConstant A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hRhoLeSq : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJNonneg : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hRhoLeSq hJNonneg]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (hOneLeRho.trans hRhoLeSq) hJNonneg]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hSectionSpec : K.S.ForMostGoodPrimes ((1 : ℕ) * K.μ) fun P => IsFrameAtPrime P w' ∧ ∀ v, K.S.IsFrameApproximationAtPrime P Z
        (addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.CoordPolynomial)) w') a (g v • y) (K.invLogPow 60)
          ((99 : ℕ) * K.π) :=
      (primeFilter K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (hMoveAgreeOn K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (hFiberEstimate4 v).1 (hFiberEstimate4 v).2⟩
    have hAlphaGammaInj : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hPowNeZero
      · exact absurd h.symm hPowNeZero
      · rfl
    have hDiffSumLe : ∑ _β : Unit, (mass2 n K.S.κ (fun j => a (α, j)) - mass2 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (ArithmeticCore.E.WindowWeightTheory.window_weight_estimates.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.kappa_nonneg3 hDegreeCutoff).2
    have hX : ∑ v, A.D (g v • y) + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : logHouse s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibre := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.invLogPow 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hAlphaGammaInj (fun _ => hDegreeCutoff) hDiffSumLe hsN hNodeBound hX hT
      hSectionSpec
    obtain ⟨hη₁, hη₂⟩ := sqrt_shear_errors_le_third hK
    have hm := aux_le_mu hK
    refine (primeFilter K.S).mono hFibre ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.invLogPow 60 := mul_nonneg (Nat.cast_nonneg _) (hK.errorBound_pos 60).le
      linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
