/- Reading edition
Bounds distances after applying the prime map to natural multiples and converts a scaled
approximation estimate into an error of at most four times the original tolerance.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem dist_nu_smul_le {A : ArithmeticModel} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu2 ((m : ℝ≥0) • x)) ((A.pl q).nu2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).center_properties _ _).1.trans ?_
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_truncation_le (A.pl q).mass_eq_one x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq {A : ArithmeticModel} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le_of_smul {A : ArithmeticModel} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hOneLeK19 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hOneLeK19 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem consequencePair_holds : ConsequencePairReduction := by
  intro hScalingLaws hFirstConseq hAuxInput hSecondConseq A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVarSpec, exists_renaming_of_common_target⟩ := hScalingLaws.var
  have hN := hK.num
  obtain ⟨h, hhProp, hExists15⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, hExists15⟩ := hExists15
  refine ⟨B, hB, fun q hqW hqLe m hGapLe hBound => ?_⟩
  have hStep := hExists15 q hqW hqLe m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hPowCastEqExp : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have hExpErrorLe : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.hXAux) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowCastEqExp, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.hXAux) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.prime_pow_real_pos 60), mul_comm]
      exact hN.piBound2.2.1
    have h3 := hN.hundred_mul_div_pow_le_of_lt hN.piBound2.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.piBound2.1.le (hN.prime_pow_real_pos 60).le
    rw [mul_assoc]
    linarith
  have hBaseRelation := hc.hCoordFamily
  have hShiftSpec := hVarSpec Z z 0 hBaseRelation α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := exists_renaming_of_common_target Z (transvectionElem Z α γ 1 (u : ℤ)) z 0 _ hBaseRelation hShiftSpec
  have hAtScaledPi : IsAdapted (renameFamily2 g Z) (transvectionElem Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold IsAdapted at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.piBound2.1.le (hN.one_le_lam_pow 20)
  have hAtPi : IsAdapted (renameFamily2 g Z) (transvectionElem Z α γ 1 (u : ℤ)) K.π := by
    unfold IsAdapted at hAtScaledPi ⊢
    linarith
  have happ : map_mem2 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = transvectionElem Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [map_mem2, transvectionElem, hu]
    · simp [map_mem2, transvectionElem, hβ]
  refine ⟨g, happ ▸ hAtScaledPi, ?_⟩
  have hOneLeK19 : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.invLogPow 60 := hN.one_le_inv_log_pow_of_le_sixty le_rfl
  have hL := hFirstConseq K hN σ
  have hAuxResult := hAuxInput K hN Z (transvectionElem Z α γ 1 (u : ℤ)) z g hBaseRelation hc.hundred_le_lam hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.Q_lower_bound.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.WittRepresentable Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.invLogPow 60) 100 1 :=
    hL.hCardBound4 Z a y (K.invLogPow 60) 100 hc.hCardBound4 hc.shifted_power_root_bound
  have hTransvectionZero : transvectionElem Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [transvectionElem]
    · simp [transvectionElem, hβ]
  have h0 : K.WittRepresentable Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.invLogPow 60)) 98 2 := by
    have := hhProp 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [hTransvectionZero] at this
  have d0 := hSecondConseq K hN Z _ _ _ _ _ _ 100 98 1 2 hAuxResult.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have hDistYLe : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_smul hOneLeK19 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [hPowCastEqExp]
    exact Real.exp_le_exp.2 hBound
  have hU := hhProp u hu_le
  have hgy : K.WittRepresentable (transvectionElem Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.invLogPow 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ hAtPi (hL.mv Z _ _ _ _ _ g hBaseRelation.1 hy)
  have d1 := hSecondConseq K hN (transvectionElem Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (hAuxResult.2.2 hAtPi) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.actOn_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_smul hOneLeK19 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hSmulNu : g • (A.pl q).nu2 ((m : ℝ≥0) • y) = (A.pl q).nu2 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.placeData_actOn q g ((m : ℝ≥0) • y) 0 ((A.pl q).nu2 0)).1]
    exact congrArg _ (A.actOn_smul g _ y)
  have e1 := (dist_nu_smul_le q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have hDistTrans := (dist_nu_smul_le q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left hDistYLe (Nat.cast_nonneg m))
  rw [dist_comm] at hDistTrans hStep
  have hMulMonoLe := mul_le_mul_of_nonneg_left (hN.hundred_mul_inv_log_pow_le_of_lt (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have hMulNonneg : 0 ≤ (m : ℝ) * K.invLogPow 60 := mul_nonneg (Nat.cast_nonneg m) (hN.errorBound_pos 60).le
  rw [hSmulNu]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).nu2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).nu2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.invLogPow 60) + m * K.invLogPow 60 + m * (4 * K.invLogPow 60) := add_le_add (add_le_add e1 hStep) hDistTrans
    _ ≤ m * K.invLogPow 59 := by linarith

end ArithmeticCore.E.InfiniteDepthScaling
