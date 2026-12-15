/- Reading edition
Defines integral support data with prescribed shear matrices and common range, height, and
centered norm, then derives evaluation inequalities at pairs (u, 1) and (1, u).
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {k : ℕ}

structure UniformShearSupport (d : DegreeTheory A) (E : ArithmeticModel.IntegralSupportData A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  mappedLift : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, norm2 (E.z v).center2 = n₀

variable {E : ArithmeticModel.IntegralSupportData A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace UniformShearSupport

theorem eval_eq_fst_add_mul_snd (h : UniformShearSupport d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [ArithmeticModel.IntegralSupportData.u, h.mappedLift]

theorem agreeOff (h : UniformShearSupport d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.IsAdapted (intPairToRat p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.ratio_scalar_descends v (intPairToRat p) = p.1 + (v : ℕ) * p.2 := by simp [LocalModels.Data2.ratio_scalar_descends, E.cast, h.mappedLift, intMatrixCast, intPairToRat]
  rw [this]
  positivity

theorem sum_local_evaluations_le (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (wittAdditionPullback : IsCoprime p.1 p.2) : ∑ v, A.auxiliary_structure_of_components (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) ≤
      A.auxiliary_structure_of_components p.1 (E.eval2 (intPairToRat p)) (E.z 0) +
        k * (ht p * n₀ * norm2 (E.eval2 (intPairToRat p)).center2 + evaluationError C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range wittAdditionPullback (h.agreeOff h₁ h₂) (by simp [ArithmeticModel.LocalPointData.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.eval_eq_fst_add_mul_snd 0]
  simpa [mul_add] using tail

theorem sum_trivial_heights (h : UniformShearSupport d E ρ D₀ n₀) : ∑ v, d.adjustedD (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.adjustedD_triv, h.height]
end UniformShearSupport

theorem ht_nat_one {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem ht_one_nat {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem max_log_sub_log_abs_eq_zero {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem UniformShearSupport.fin (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm2 (E.eval2 (intPairToRat (u, 1))).center2 ^ 2 - k * (Real.log u * n₀ * norm2 (E.eval2 (intPairToRat (u, 1))).center2) +
      d.D (E.eval2 (intPairToRat (u, 1))) - (k + 1) * D₀ - (k + 1) * evaluationError C (k + 1) ρ E.H ≤
    A.auxiliary_structure_of_components u (E.eval2 (intPairToRat (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.agreeOff h₁ one_pos)
    (by simp [ArithmeticModel.LocalPointData.triv])).1
  have hEvalBound12 := h.sum_local_evaluations_le hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have hSumZero : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [ht_nat_one (by omega)]
      exact max_log_sub_log_abs_eq_zero (by omega) (by rw [h.eval_eq_fst_add_mul_snd]; simp)
  rw [hSumZero, h.sum_trivial_heights, d.adjustedD_triv] at main
  rw [ht_nat_one (by omega)] at main hEvalBound12
  linarith

theorem UniformShearSupport.inf2 (h : UniformShearSupport d E ρ D₀ n₀) (hF : d.LocalEvaluationBounds C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm2 (E.eval2 (intPairToRat (1, u))).center2 ^ 2 - k * (Real.log u * n₀ * norm2 (E.eval2 (intPairToRat (1, u))).center2) +
      d.D (E.eval2 (intPairToRat (1, u))) - (k + 1) * D₀ - (k + 1) * evaluationError C (k + 1) ρ E.H ≤
    d.laurentVolumeCorrection (E.eval2 (intPairToRat (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.agreeOff one_pos h₂)
    (by simp [ArithmeticModel.LocalPointData.triv])).2.2 0 (by rw [h.mappedLift, Matrix.one_fin_two]; simp) (by simp; omega)
  have hEvalBound12 := h.sum_local_evaluations_le hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.auxiliary_structure_of_components 1 (E.eval2 (intPairToRat (1, u))) (E.z 0) = 0 := by
    simpa using ArithmeticModel.abs_valuationPairing_le one_ne_zero (E.eval2 (intPairToRat (1, u))) (E.z 0)
  have hSumZero : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvMem => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvMem).2 (Fin.ext e)
        omega
      rw [ht_one_nat (by omega)]
      exact max_log_sub_log_abs_eq_zero (by omega) (by rw [h.eval_eq_fst_add_mul_snd]; nlinarith)
  rw [hSumZero, h.sum_trivial_heights, d.adjustedD_triv] at main
  rw [ht_one_nat (by omega)] at main hEvalBound12
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main hEvalBound12
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
