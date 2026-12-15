/- Reading edition
Uses bounds on the chain budget increment to establish the required adjacent coordinate
condition at every step up to the prescribed chain length.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem xAux_add_le_L {K : ValueContext d n} (hK : K.Admissible6) : K.hXAux + K.S.logP2 ≤ K.L := by
  have h1 := hK.xs2.2.2.1
  have h2 := hK.hundred_mul_div_pow_le_of_lt hK.j_pos.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_le_J {K : ValueContext d n} (hK : K.Admissible6) : K.L ≤ K.J :=
  div_le_self hK.j_pos.le (hK.one_le_lam_pow 13)

theorem chain_step_condition_of_le_length {K : ValueContext d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.Admissible6) (progression2 : ChainLayout K dep τ)
    (R : boundedProductExpansion K dep τ) (β : SignedDigitExpansion dep) (i : ℕ) (hi : i + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot β)) :
    K.TransvectionHypotheses R.Z (budget K dep) (chainIndex K dep β (i + 1)) (chainIndex K dep β i) (action2 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (progression2.hRowBounds (G.SignedDigitExpansion.slot β)).2.1
  have hiLe : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.hCoordFamily, fun δ => (progression2.size δ).2, progression2.card.1, ?_, ?_, R.hYp.1, R.hYp.2, ?_, progression2.sum.2.1⟩
  · intro h
    have := (progression2.hChainInj β β (i + 1) i hi1 hiLe h).2
    omega
  · rw [progression2.hChainLevel β i hiLe, progression2.hChainLevel β (i + 1) hi1]
    have h1 := xAux_add_le_L hK
    have h2 := hK.xs2.2.1
    push_cast
    linarith
  · have e1 : (fun j => action2 K dep τ (chainIndex K dep β (i + 1), j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) (i + 1) :=
      funext fun j => progression2.hChainCoord β (i + 1) j hi
    have e0 : (fun j => action2 K dep τ (chainIndex K dep β i, j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 β) i :=
      funext fun j => progression2.hChainCoord β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact progression2.hStepRel2 β i
end

theorem matrixBound_holds : MatrixBoundReduction := by
  intro hInfDepth hInitial hFiltration combinedConsequence A d n ι _ _ K dep τ hK hS R hCutNonneg M hMPos hM hMb
  obtain ⟨-, -, -, -, -, -, -, hDepthAux, most_primes_and, hMostFinset, exists_prime_of_most_primes, most_primes_of_forall, -, hTail, -⟩ := hInfDepth.isWellFormed
  obtain ⟨-, -, -, transfer, -⟩ := hInfDepth.rep
  have hN := hK.num
  have progression2 := hInitial K dep τ hN hS
  have hFilter := hFiltration K hN
  have hμ := hN.mu_nonneg
  have hMostUniv := hMostFinset K.S (Finset.univ : Finset (DigitLayerIndex K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + budget K dep (chainIndex K dep x.1 x.2) + K.hXAux ≤ budget K dep (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → HasAdaptedRenamingWithSmallDisplacement (A := A) (q := P) R.Z ((A.pl P).nu2 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (chainIndex K dep x.1 ((x.2 : ℕ) + 1))
          (v (chainIndex K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (chainIndex K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ slotExponent K τ (G.SignedDigitExpansion.slot x.1)
      · exact hDepthAux K.S _ _ _ _ (combinedConsequence K hK R.Z (budget K dep) _ _ (action2 K dep τ) R.yp
          (chain_step_condition_of_le_length hN progression2 R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact hDepthAux K.S 0 _ _ _ (most_primes_of_forall K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.ActiveKeysBounded (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine hFilter.low _ _ (hFilter.smul (K.Q ^ 24) 1 R.y₀ R.extension9.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num)
  have hMostSmall := hMostFinset K.S hCutNonneg.toFinset K.S.levelBounds3
    (fun ω P => A.mapVector P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => hDepthAux K.S _ _ _ _
      (transfer K.S _ _ hy₀ (hFilter.low 1 _ (R.thetaProp ω).1 (hN.one_le_q_pow 60))) le_rfl fun P _ h => h.1
  have hTailBound := hTail K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have hMostAnd := most_primes_and K.S _ _ _ _ (most_primes_and K.S _ _ _ _ hMostUniv hMostSmall) hTailBound
  have hU : ((Finset.univ : Finset (DigitLayerIndex K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast progression2.card.2.1
  have hQLePowFifteen : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_mono2 (show 1 ≤ 15 by norm_num)
  have hC : (hCutNonneg.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le hCutNonneg).trans hMPos) hQLePowFifteen
  have hQLePowTwenty : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.pow_mono2 (show 1 ≤ 20 by norm_num)
  have hQJLeMu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right hQLePowTwenty hN.j_pos.le).trans hN.q_pow_twenty_mul_j_le_mu2
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.hundred_le_q_real2]) hμ
  have hUMul := mul_le_mul_of_nonneg_right hU hμ
  have hCMul := mul_le_mul hC hN.levelBounds3.2.1 hN.levelBounds3.1 (hN.prime_pow_real_pos 15).le
  have hPowMono := mul_le_mul_of_nonneg_right (hN.hundred_mul_q_pow_le_of_lt_real (show 15 < 60 by norm_num)) hμ
  have hPowMuNonneg : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.prime_pow_real_pos 15).le hμ
  obtain ⟨q, hq, ⟨hqLower, hqUpper⟩, hqProp, -⟩ := exists_prime_of_most_primes K.S _ _ hMostAnd (hN.lt_card_of_le_q_pow_mul_mu (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.logP2 := (K.S.hP q hq).2
  have hLogQPos : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hAux := xAux_add_le_L hN
  have hzBound := hN.xs2.2.1
  have hzJ := hN.xs2.2.2.1
  have hLogPos := L_le_J hN
  have hpos : 0 ≤ (K.L - K.hXAux) / Real.log (q : ℕ) := div_nonneg (by linarith) hLogQPos.le
  have hhi : (⌊(K.L - K.hXAux) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.hXAux :=
    (le_div_iff₀ hLogQPos).1 (Nat.floor_le hpos)
  have hlo : K.L - K.hXAux < ((⌊(K.L - K.hXAux) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLogQPos).1 (Nat.lt_floor_add_one _)
  have hFloorPos : 0 < ⌊(K.L - K.hXAux) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLogQPos).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.hXAux) / Real.log (q : ℕ)⌋₊, ⟨hq, hFloorPos, by linarith, hhi, fun β i hi => ?_⟩, hqProp,
    fun ω hω => hqUpper ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (progression2.hRowBounds (G.SignedDigitExpansion.slot β)).2.1)
  have hFloorBound : (⌊(K.L - K.hXAux) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + budget K dep (chainIndex K dep β i) + K.hXAux ≤
      budget K dep (chainIndex K dep β (i + 1)) := by
    rw [progression2.hChainLevel β i hi1.le, progression2.hChainLevel β (i + 1) hi1]
    push_cast
    linarith
  exact hqLower ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hFloorBound (by linarith [hN.xs2.1])

end ArithmeticCore.E.InfiniteDepthScaling
