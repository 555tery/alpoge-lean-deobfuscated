/- Reading edition
Bounds sums of shifted local relations by evaluation defects and averages over an integer
interval to select a step satisfying the support bound.
-/

import P.ExplicitBounds.W.WeightedEvaluationDefectBound
import P.ExplicitBounds.T.TranslatedFiberEvaluationComparison

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

private theorem sum_shifted_rel_le_eval_defect {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.IsAdapted (0, 1))
    (hs' : E.IsAdapted ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ) ((E.eval2 (0, 1)).step a)
      ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ EvaluationDefects.totalLocalDefect E ℓ := by
  set f : ℤ → ℝ := fun a => LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.eval2 (0, 1)).step a) ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := by
    have h := E.toData2.supportFiltration_eval_boundedBy (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.supportFiltration_eval_of_adapted h₀] at h
  have hI₁ : LocalModels.IsIntegerStep (E.eval2 ((s : ℚ), 1)) E.degree2 := by
    have h := E.toData2.supportFiltration_eval_boundedBy (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.supportFiltration_eval_of_adapted hs'] at h
  have hGkNonneg : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.degree2)).image fun j : ℕ => (E.degree2 : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.degree2 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.degree2 : ℝ) := by exact_mod_cast h
      have e₀ : (E.eval2 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.eval2 (0, 1)).anti hc)
      have e₁ : (E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.eval2 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, LocalRelations.localShiftedRel, e₀,         e₁, Closed2.joinShiftedUnit]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.degree2 : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.degree2 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.degree2 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.eval2 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.eval2 (0, 1)).anti hc)
      simp only [hf, LocalRelations.localShiftedRel, e₀, ArithmeticModel.lift_bot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hShiftedTermLe : ∀ j ∈ Finset.range (2 * E.degree2),
      f ((E.degree2 : ℤ) - j) ≤ A.localDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.product_le_sections (j + 1)) := by
    intro j _
    have h := shifted_rel_le_evaluation_bound E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, LocalRelations.localShiftedRel, ArithmeticModel.localDefect_eq_toReal]
    push_cast
    exact ENNReal.toReal_mono
      (ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ (ArithmeticModel.generated_sections_of_finite_basic
          E.toData2 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.degree2), f ((E.degree2 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ EvaluationDefects.totalLocalDefect E ℓ := Finset.sum_le_sum hShiftedTermLe

theorem support_step_bound : SupportStepBound := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => LatticeReductionBounds.shiftedRelation A u G ((E.eval2 (0, 1)).step a)
    ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ supportDefectBound d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ) ((E.eval2 (0, 1)).step a)
              ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, LatticeReductionBounds.shiftedRelation, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction u, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (sum_shifted_rel_le_eval_defect d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ supportDefectBound d E := weighted_evaluation_defects_le d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => supportDefectBound d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end ArithBounds.LocalDegreeBounds
