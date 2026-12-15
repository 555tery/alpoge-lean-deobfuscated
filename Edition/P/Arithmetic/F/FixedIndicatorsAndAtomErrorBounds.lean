/- Reading edition
Shows that fixed subobjects have invariant indicator filtrations and bounds the
accumulated error for families with at most Q atoms.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Filtrations.F.FiltrationGramLayerIntegrals
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem modularAction_indicator_of_fixed {F' : Type} [Field F'] (B : EquivariantModel F') (g : finiteRenamingGroup) {S : B.M.Sub Unit}
    (hS : (B.act.hom g).app Unit S = S) : B.modularAction g (Filtration2.indicator2 S) = Filtration2.indicator2 S := by
  refine Filtration2.ext (funext fun c => ?_)
  rw [EquivariantModel.actOn_step, Filtration2.step_indicator]
  split_ifs
  · simp
  · exact hS
  · simp

theorem atomCount_mul_error_le_sq {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (hK : K.Admissible6) {α : Type}
    (x : LatticeExpression α) (hAtomCount2 : atomCount x ≤ K.Q) :
    (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (atomCount x : ℝ) ≤ K.Q := by exact_mod_cast hAtomCount2
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.prime_pow_real_pos 32) (hK.pow_mono2 (by norm_num))
  have hInvQPowThirtyTwoPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 32 := one_div_pos.2 (hK.prime_pow_real_pos 32)
  have hInvQPowPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.prime_pow_real_pos 31)
  have e₂ : (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (atomCount x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.q_pow_mul_div_q_pow_of_eq_add 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.hundred_mul_div_pow_le_of_lt zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  rw [e₅]
  linarith

theorem atomCount_holds : AtomCountReduction := by
  intro _ fix hInitialJoint hJointAux A d n ι _ _ K dep τ a hK hS V x hx hAtomCount2
  have hat : x.everyAtom fun i => a.HasLocalSubmoduleApproximation (V.val i) (V.agreeOn i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    LatticeExpression.everyAtom.mono (fun i hi => ((hJointAux a hK hS V).2 i hi).1) hx
  have hc : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.hundred_mul_q_pow_le_of_lt (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((atomCount x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨hGenerated, hGeneratedAux, B, hB, hMainBound⟩ := (hInitialJoint a hK hS).1 V.val V.agreeOn _ _ x hat hc
  have hfix : a.IsStabilizerInvariant fun P E => x.eval fun i => V.agreeOn i P E :=
    (fix a).2 V.agreeOn x fun i => (fix a).1 _ _ _ _
  refine ⟨hGenerated, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right hc' hK.mu_nonneg), fun P hP hPCond E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.d_zero_pos.le
    linarith
  obtain ⟨hEvalCond, hd⟩ := hMainBound P hP hPCond
  refine ⟨(N : ℝ≥0) • Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E), fun h hh => ?_, ?_⟩
  · show (A.res P).modularAction h _ = _
    rw [EquivariantModel.actOn_smul, modularAction_indicator_of_fixed _ h (hfix P hP hEvalCond E hE.1 h hh)]
  · rw [ArithmeticModel.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul, ArithmeticModel.reduce_indicator, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (Filtration2.indicator2 (A.red P (x.eval V.val))) (Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E)) ^ 2 ≤
        (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [AuxiliaryTheory.Filtration2.FiltrationGeometry.dist_indicator_sq]
      exact (hd E hE).trans (atomCount_mul_error_le_sq hK x hAtomCount2)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.prime_pow_real_pos 15)).le
    have h₁ := dist_nonneg (x := Filtration2.indicator2 (A.red P (x.eval V.val))) (y := Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (Filtration2.indicator2 (A.red P (x.eval V.val))) (Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E)) = δ at key h₁ ⊢
    nlinarith

end ArithmeticCore.E.InfiniteDepthScaling
