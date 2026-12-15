/- Reading edition
Proves that fixed subobjects have invariant indicator filtrations and bounds accumulated
errors when the number of atoms is at most Q.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Filtrations.F.FiltrationGramLayerIntegrals
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

namespace RenamingControl

theorem modular_action_bool_indicator_of_fixed {F' : Type} [Field F'] (B : EquivariantModel F') (g : finiteRenamingGroup)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.modularAction g (Filtration2.indicator2 S) = Filtration2.indicator2 S := by
  refine Filtration2.ext (funext fun c => ?_)
  rw [EquivariantModel.actOn_step, Filtration2.step_indicator]
  split_ifs
  · simp
  · exact hS
  · simp

theorem atom_count_mul_error_le_sq {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {α : Type} (x : LatticeExpression α)
    (hAtomCount2 : atomCount x ≤ K.Q) :
    (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (atomCount x : ℝ) ≤ K.Q := by exact_mod_cast hAtomCount2
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.prime_pow_real_pos 32) (hK.pow_mono2 (by norm_num))
  have e₂ : (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (atomCount x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (atomCount x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.Q_pow_mul_div_pow 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.hundred_mul_div_pow_le zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hInvQPowPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.prime_pow_real_pos 31)
  rw [e₅]
  linarith

end RenamingControl

open RenamingControl in
theorem renaming_control_of_stabilizer : stabilizerConsequence := by
  intro _ fix hFix hSecond A n ι _ _ K dep τ a hK hS V x hx hAtomCount2
  have hat : x.everyAtom fun i => a.HasLocalSubmoduleApproximation (V.val i) (V.agreeOn i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    LatticeExpression.everyAtom.mono (fun i hi => ((hSecond a hK hS V).2 i hi).1) hx
  have hc : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.hundred_mul_pow_le_pow_nat (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((atomCount x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨hGenerated, hGeneratedAux, B, hB, hMainBound⟩ := (hFix a hK hS).1 V.val V.agreeOn _ _ x hat hc
  have hfix : IsStabilizerInvariant (K := K) (dep := dep) fun P E => x.eval fun i => V.agreeOn i P E :=
    (fix K dep).2 V.agreeOn x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim2
  refine ⟨hGenerated, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.mu_nonneg) hdim), fun P hP hPMem E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.D_pos2.le
    linarith
  have hd := hMainBound P hP hPMem
  refine ⟨(N : ℝ≥0) • Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E), fun h hh => ?_, ?_⟩
  · change (A.upper_companion P).modularAction h _ = _
    rw [EquivariantModel.actOn_smul, modular_action_bool_indicator_of_fixed _ h (hfix P hP E hE.1 h hh)]
  · rw [LocalExpansionData.reduce_smul, AuxiliaryTheory.MetricCone.dist_smul_smul, LocalExpansionData.reduce_indicator, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (Filtration2.indicator2 (A.reduce2 P (x.eval V.val))) (Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [AuxiliaryTheory.Filtration2.FiltrationGeometry.dist_indicator_sq]
      exact (hd E hE).trans (atom_count_mul_error_le_sq hK x hAtomCount2)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.prime_pow_real_pos 15)).le
    have h₁ := dist_nonneg (x := Filtration2.indicator2 (A.reduce2 P (x.eval V.val)))
      (y := Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (Filtration2.indicator2 (A.reduce2 P (x.eval V.val)))
      (Filtration2.indicator2 (x.eval fun i => V.agreeOn i P E)) = δ at key h₁ ⊢
    nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
