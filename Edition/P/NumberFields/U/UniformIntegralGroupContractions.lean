/- Reading edition
Combines admissible parameter bounds, filtration estimates and integral representations to
obtain single-step contractions for most good primes and establish uniform integral group
laws.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ExistsGrowthPrimeAvoidingDivisor

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem x_aux_add_margin_le_step {K : ValueContext A n} (hK : K.Admissible6) : K.hXAux + K.S.logP2 ≤ K.L := by
  have h1 := hK.xs2.2.2.1
  have h2 := hK.hundred_mul_div_pow_le hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem two_x_aux_le_step {K : ValueContext A n} (hK : K.Admissible6) : 2 * K.hXAux ≤ K.L := by
  have h1 := hK.xs2.2.2.1
  have h2 := hK.hundred_mul_div_pow_le hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 := hK.xs2.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem step_le_J {K : ValueContext A n} (hK : K.Admissible6) : K.L ≤ K.J :=
  div_le_self hK.j_pos.le (hK.one_le_lam_pow 13)

theorem smul_Q_pow_satisfies {K : ValueContext A n} (hK : K.Admissible6) (zero_add_shift_eq_mixed_add_zero : FiltrationBoundLaws K) {c : ℕ} (y : A.M.F)
    (hy : K.HasScaledBounds (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.ActiveKeysBounded (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine zero_add_shift_eq_mixed_add_zero.low _ _ (zero_add_shift_eq_mixed_add_zero.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.Q_lower_bound; omega) (by omega)

theorem chain_step_contraction (integralRep2 : IntegralRepresentation) {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.Admissible6) (zero_add_shift_eq_mixed_add_zero : ForMostGoodPrimesLaws K.S) (progression2 : LayeredChainIndexLaws K dep τ) (R : boundedProductExpansion K dep τ) (x : DigitLayerIndex K dep) :
    K.S.ForMostGoodPrimes K.μ fun P => (x.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + budget K dep (chainIndex K dep x.1 x.2) + K.hXAux ≤
        budget K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      HasAdaptedRenamingWithSmallDisplacement (X := A.X P.1) R.Z ((A.bracket2 P.1).nu2 ((m : ℝ≥0) • R.yp))
        (mapFirstCoordinate (singleCoordinateShear (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) (chainIndex K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (progression2.hRowBounds (G.SignedDigitExpansion.slot x.1)).2.1
    have hIndexLe : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hChainNe : chainIndex K dep x.1 ((x.2 : ℕ) + 1) ≠ chainIndex K dep x.1 x.2 := by
      intro h
      have := (progression2.hInj33 _ _ _ _ hi1 hIndexLe h).2
      omega
    have hIntEq : IndexIntegrality.int (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) = IndexIntegrality.int (chainIndex K dep x.1 x.2) :=
      (progression2.kind.1 _ _).trans (progression2.kind.1 _ _).symm
    have hBudgetStep : budget K dep (chainIndex K dep x.1 x.2) + 2 * K.hXAux ≤
        budget K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [progression2.valueAt _ _ hIndexLe, progression2.valueAt _ _ hi1]
      have := two_x_aux_le_step hK
      push_cast
      linarith
    have e1 : (fun j => action2 K dep τ (chainIndex K dep x.1 ((x.2 : ℕ) + 1), j)) =
        scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => progression2.hWeight17 _ _ j hx
    have e0 : (fun j => action2 K dep τ (chainIndex K dep x.1 x.2, j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 x.1) x.2 :=
      funext fun j => progression2.hWeight17 _ _ j (Nat.le_of_succ_le hx)
    have hint : InterlacingTails (fun j => action2 K dep τ (chainIndex K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => action2 K dep τ (chainIndex K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact progression2.compat7 x.1 x.2
    exact zero_add_shift_eq_mixed_add_zero.mono (integralRep2 K hK R.Z (budget K dep) _ _ (action2 K dep τ) R.yp R.hCoordFamily
      (fun δ => (progression2.size δ).2) progression2.card.1 hChainNe hIntEq hBudgetStep R.hYp.1 R.hYp.2 hint) le_rfl
      fun P _ h _ => h
  · exact zero_add_shift_eq_mixed_add_zero.mono (zero_add_shift_eq_mixed_add_zero.of_forall (q := fun _ => True) fun _ _ => trivial) hK.mu_nonneg
      fun _ _ _ h => absurd h hx

end ExistsGrowthPrimeAvoidingDivisor

open ExistsGrowthPrimeAvoidingDivisor in
theorem uniform_integral_group_laws2 : primeExistenceReduction := by
  intro hSlopeInput transfer initialInput filtrationLaws integralRep2 A n ι _ _ K dep τ hN hS R cutSet M hMPos hM hMb
  have zero_add_shift_eq_mixed_add_zero := hSlopeInput K.S
  have progression2 := initialInput K dep τ hN hS
  have mk := filtrationLaws K hN
  have hμ := hN.mu_nonneg
  have hExceptionalBound := hN.levelBounds3.1
  have hExceptionalLeMu := hN.exceptionalPrimeBound_le_mu
  have hEnergy := zero_add_shift_eq_mixed_add_zero.all (Finset.univ : Finset (DigitLayerIndex K dep)) K.μ _
    fun x _ => chain_step_contraction integralRep2 hN zero_add_shift_eq_mixed_add_zero progression2 R x
  have hRangeBound := zero_add_shift_eq_mixed_add_zero.all (Finset.range K.j₀) (K.S.levelBounds3 + K.S.levelBounds3)
    (fun l P => A.B.mapVector P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.mapVector P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.replicate2.2.2 l (Finset.mem_range.1 hl).le).1
      have hMvSpec := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.Q_lower_bound; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLow := mk.low _ _ hMvSpec (Nat.pow_le_pow_right hQ (by norm_num))
      exact zero_add_shift_eq_mixed_add_zero.and
        (zero_add_shift_eq_mixed_add_zero.mono (transfer K.S _ _ (smul_Q_pow_satisfies hN mk _ hU le_rfl) hLow).2.2 le_rfl
          fun _ _ h => h.1)
        (zero_add_shift_eq_mixed_add_zero.mono (transfer K.S _ _ (smul_Q_pow_satisfies hN mk _ hMvSpec le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.ActiveKeysBounded (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.replicate2.2.2 0 (Nat.zero_le _)).1
    rw [R.replicate2.1] at h0
    exact smul_Q_pow_satisfies hN mk _ h0 (by norm_num)
  have hCutAll := zero_add_shift_eq_mixed_add_zero.all cutSet.toFinset K.S.levelBounds3
    (fun ω P => A.B.mapVector P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => zero_add_shift_eq_mixed_add_zero.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.consistency ω).1 (hN.one_le_Q_pow 200))).2.2 le_rfl fun _ _ h => h.1
  have hDepth := zero_add_shift_eq_mixed_add_zero.depth M (K.Q * K.J) hM hMb
  have projectiveStar := zero_add_shift_eq_mixed_add_zero.and (zero_add_shift_eq_mixed_add_zero.and (zero_add_shift_eq_mixed_add_zero.and hEnergy hRangeBound) hCutAll) hDepth
  have hPrimePowPos := hN.prime_pow_real_pos 15
  have hU : ((Finset.univ : Finset (DigitLayerIndex K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast progression2.card.2.1
  have hQLePowFifteen : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_mono2 (show 1 ≤ 15 by norm_num)
  have hTwoQSqLe : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.prime_pow_real_pos 2]) (hN.hundred_mul_pow_le_pow (show 2 < 15 by norm_num))
  have hC : (cutSet.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le cutSet).trans hMPos) hQLePowFifteen
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have hQJLeMu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.pow_mono2 (show 1 ≤ 20 by norm_num))
      hN.j_pos.le).trans hN.Q_pow_mul_J_le_mu
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hExceptionalLeMu hExceptionalBound hPrimePowPos.le
  have hRangeCardLe : ((Finset.range K.j₀).card : ℝ) * (K.S.levelBounds3 + K.S.levelBounds3) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.levelBounds3 + K.S.levelBounds3)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.prime_pow_real_pos 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hTwoQSqLe hμ
  have hTwoQJLe : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.hundred_le_Q]) hQLePowFifteen) hμ
  have hPowMono := mul_le_mul_of_nonneg_right (hN.hundred_mul_pow_le_pow (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hPSmall⟩, hPc⟩, hPRest⟩ := zero_add_shift_eq_mixed_add_zero.exists_of_lt_card projectiveStar (hN.lt_card_of_le (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.logP2 := (K.S.hP P hP).2
  have hLogPPos : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hStepAux := x_aux_add_margin_le_step hN
  have hStepLeJ := step_le_J hN
  have hzJ := hN.xs2.2.2.1
  have hzs := hN.xs2.1
  have hpos : 0 ≤ (K.L - K.hXAux) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLogPPos.le
  have hhi : (⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.hXAux :=
    (le_div_iff₀ hLogPPos).1 (Nat.floor_le hpos)
  have hlo : K.L - K.hXAux <
      ((⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLogPPos).1 (Nat.lt_floor_add_one _)
  have hFloorPos : 0 < ⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLogPPos).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.joinShiftedUnit P hP).2, hFloorPos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hPSmall l (Finset.mem_range.2 hl)⟩, hPRest,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (progression2.hRowBounds (G.SignedDigitExpansion.slot β)).2.1)
  have hBudgetStep : (⌊(K.L - K.hXAux) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      budget K dep (chainIndex K dep β i) + K.hXAux ≤ budget K dep (chainIndex K dep β (i + 1)) := by
    rw [progression2.valueAt β i hi1.le, progression2.valueAt β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hBudgetStep (by linarith)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
