/- Reading edition
Combines logarithmic comparison inequalities, a weighted radical lower bound, a modular
fibre degree bound, and an abc-to-invariant bound to prove the abc modular parametrization
bound.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
import P.Consequences.C.ComplexCurveLatticeUniformization
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArithmeticResults

open Real CongruenceSubgroup

private lemma one_le_curveWeightedRadical (W : WeierstrassCurve ℤ) : 1 ≤ curveWeightedRadical W := by
  unfold curveWeightedRadical weightedRadical
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma log_1728_le_eight : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma mul_one_add_log_pow_six_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMNAux : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have hLogM2 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hLogNormBound : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have hlog : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) hMNAux
  have hAuxBound := log_1728_le_eight
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have hPowBound8 : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul hMNAux hPowBound8 (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma rpow_one_sixth_eq_rpow_one_twelfth_sq {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem abc_modular_parametrization_bound2 (hD : ModularFibreDegreeBound) (hS : AbcToInvariantBound) :
    AbcModularParametrizationBound := by
  intro hConstSpec ε K hε hEpsSmall hK hEstimate20 W hΔ hMin2
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := hConstSpec W hΔ
  have hComplexDiscNe : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := exists_complex_weierstrass_periods _ hComplexDiscNe
  have hCurveData : isCompatibleModularCurveData W L f := ⟨hΔ, hMin2, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, hdeg, hDBound2⟩ := hD W L M f hCurveData
  refine ⟨L, M, f, c, D, hCurveData, hdvd, hc, hper, hdeg, ?_⟩
  set N := curveWeightedRadical W
  have hN : 1 ≤ N := one_le_curveWeightedRadical W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have hComp2 := mul_one_add_log_pow_six_le hM hN hMN
  set S := invariantSize (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have hRoot5 := hS ε K hε hEpsSmall hK hEstimate20 W hΔ hMin2
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ importedSizeRoot ε K N ^ 2 := by
    rw [rpow_one_sixth_eq_rpow_one_twelfth_sq hS0]
    exact pow_le_pow_left₀ hr0 hRoot5 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := hDBound2
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * importedSizeRoot ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * importedSizeRoot ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * importedSizeRoot ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end ArithmeticResults
