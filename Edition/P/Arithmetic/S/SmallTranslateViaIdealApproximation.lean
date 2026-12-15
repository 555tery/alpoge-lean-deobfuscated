/- Reading edition
Derives the small translate multiplier statement from fractional ideal approximation using
the exponential of the positive logarithm to control nonnegative quantities.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements
import P.NumberFields.B.BalancedAlgebraicIntegerFactorizationPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields Module
open ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension.MainProof3 (place_le_house house_le_of_forall_place_le4 log_house_le_log_of_house_le)

namespace SmallTranslateMultiplier

private lemma le_exp_posLog2 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (Real.posLog x) := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

end SmallTranslateMultiplier

open SmallTranslateMultiplier in
theorem translate_reduction : TranslateReduction := by
  intro hComponentAux F _ _ Φ _ y u N b hu hb
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hNonneg6 : 0 ≤ (Fintype.card Φ : ℝ) * b := by
    rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨f⟩⟩
    · simp
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      have h0 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (y f : F)) :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have h1 := hb f
      exact le_of_mul_le_mul_left (by linarith : finrank ℚ F * (0 : ℝ) ≤ finrank ℚ F * b) hd
  set A : ℝ := logHouse u + Fintype.card Φ * b with hADef
  have hA : 0 ≤ A := add_nonneg (HeightElimination.logHouse_nonneg2 u) hNonneg6
  set s : InfinitePlace F → ℝ := fun w => ∑ f, Real.posLog (w (y f : F)) with hsDef
  have hs : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun f _ => Real.posLog_nonneg
  set goodSet4 : InfinitePlace F → ℝ := fun w => Real.exp (A - s w)
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hSumMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hS : ∑ w : InfinitePlace F, (w.mult : ℝ) * s w ≤ Fintype.card Φ * (finrank ℚ F * b) := by
    simp only [hsDef, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _f : Φ, finrank ℚ F * b := Finset.sum_le_sum fun f _ => hb f
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, goodSet4 w ^ w.mult := by
    have e : ((FractionalIdeal.absNorm I : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
      rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have hExp : ∏ w : InfinitePlace F, goodSet4 w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul]
    have hLin2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - s w) =
        finrank ℚ F * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * s w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMult]
    rw [e, hExp, hLin2]
    calc ∏ w : InfinitePlace F, w (u : F) ^ w.mult ≤ ∏ w : InfinitePlace F, Real.exp (logHouse u) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _) fun w _ => ?_
          refine pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) ?_ _
          rw [logHouse, Real.exp_log (lt_max_of_lt_left one_pos)]
          exact (place_le_house w _).trans (le_max_right _ _)
      _ = Real.exp (finrank ℚ F * logHouse u) := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          have : finrank ℚ F * A = finrank ℚ F * logHouse u + Fintype.card Φ * (finrank ℚ F * b) := by
            rw [hADef]; ring
          linarith
  obtain ⟨t, ht, hApprox2⟩ := hComponentAux F I goodSet4 hI0 (fun w => Real.exp_pos _) hnorm (mixedEmbedding F (-(N : F)))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp ht
  set a : 𝓞 F := (N : 𝓞 F) + c * u
  have hw : ∀ w : InfinitePlace F, w (a : F) ≤ idealApproximationConstant F * goodSet4 w := by
    intro w
    have h := hApprox2 w
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
    have e : (a : F) = -(-(N : F) - c • (u : F)) := by
      rw [Algebra.smul_def]
      change algebraMap (𝓞 F) F ((N : 𝓞 F) + c * u) =
        -(-(N : F) - algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F u)
      rw [map_add, map_mul, map_intCast]
      ring
    calc w (a : F) = w (-(N : F) - c • (u : F)) := by rw [e]; exact w.1.map_neg _
      _ ≤ _ := h
  obtain ⟨-, hMuUpper, -⟩ := ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F
  have hμ : 0 < idealApproximationConstant F := by linarith
  have hB1 : 1 ≤ idealApproximationConstant F * Real.exp A := by
    have : 1 ≤ Real.exp A := Real.one_le_exp hA
    nlinarith
  have hlog : Real.log (idealApproximationConstant F * Real.exp A) ≤ logHouse u + Fintype.card Φ * b + Real.log (3 * idealApproximationConstant F) := by
    rw [Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (idealApproximationConstant F) ≤ Real.log (3 * idealApproximationConstant F) := Real.log_le_log hμ (by linarith)
    linarith
  have hwAux : ∀ w, goodSet4 w ≤ Real.exp A := fun w => Real.exp_le_exp.mpr (by linarith [hs w])
  refine ⟨c, ?_, fun f => ?_⟩
  · refine (log_house_le_log_of_house_le hB1 (house_le_of_forall_place_le4 fun w => ?_)).trans hlog
    exact (hw w).trans (mul_le_mul_of_nonneg_left (hwAux w) hμ.le)
  · refine (log_house_le_log_of_house_le hB1 (house_le_of_forall_place_le4 fun w => ?_)).trans hlog
    have e : ((a * y f : 𝓞 F) : F) = (a : F) * (y f : F) := by push_cast; ring
    rw [e, map_mul]
    have hy0 : 0 ≤ w (y f : F) := AbsoluteValue.nonneg _ _
    have hMulEvalBound : Real.posLog (w (y f : F)) ≤ s w :=
      Finset.single_le_sum (f := fun g => Real.posLog (w (y g : F))) (fun g _ => Real.posLog_nonneg)
        (Finset.mem_univ f)
    have h1 : goodSet4 w * w (y f : F) ≤ Real.exp A := by
      calc goodSet4 w * w (y f : F) ≤ Real.exp (A - Real.posLog (w (y f : F))) * Real.exp (Real.posLog (w (y f : F))) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (le_exp_posLog2 hy0) hy0 (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; ring_nf
    calc w (a : F) * w (y f : F) ≤ idealApproximationConstant F * goodSet4 w * w (y f : F) :=
          mul_le_mul_of_nonneg_right (hw w) hy0
      _ = idealApproximationConstant F * (goodSet4 w * w (y f : F)) := by ring
      _ ≤ idealApproximationConstant F * Real.exp A := mul_le_mul_of_nonneg_left h1 hμ.le

end ArithmeticCore.Flat
