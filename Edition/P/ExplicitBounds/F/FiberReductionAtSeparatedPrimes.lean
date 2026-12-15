/- Reading edition
Combines degree, radius and height estimates to obtain a prime block partition controlling
node separation, denominator invertibility and approximation of the reduced fiber.
-/

import P.ExplicitBounds.F.FiberInvariantsAndInterlacingMass
import P.ExplicitBounds.E.ExceptionalPrimeSetLaws
import P.ExplicitBounds.P.PowerHeightArithmetic

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

variable {A : ArithmeticModel} {σ : Type} [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sum_translated_degrees (d : DegreeTheory A) (F : TranslationFamily Z α γ y ρ k N H π') :
    ∑ v, d.D (F.nodeIntegralSupportData.z v) = k * d.D y := by
  have h v : d.D (F.nodeIntegralSupportData.z v) = d.D y := by
    have e := d.D_modularAction (F.translation v)⁻¹ (F.nodeIntegralSupportData.fin v)
    rw [F.zEq] at e ⊢
    rw [show A.toEquivariantModel.modularAction (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem totalRadius_cast_eq_mul (F : TranslationFamily Z α γ y ρ k N H π') :
    (F.nodeIntegralSupportData.degree2 : ℝ) = k * ρ := by
  change ((∑ v, F.nodeIntegralSupportData.R v : ℕ) : ℝ) = _
  simp [F.radius_eq]

private theorem scaled_max_abs_le_exp {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def fiberReductionPrimePartition : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n) (s : ℤ × ℤ) (T : ℝ),
    F.IsAdmissiblePair s → 2 * H < S.bound2 → ht s + Real.log (H + 1) ≤ T →
    S.PrimeBlockPartition (4 * (k * ρ) * F.degreeBudget3 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.restrictValue P (F.fiber2 s))
          (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (fun v => residueProjectivePoint (N v : ZMod P))
        (fun v => A.restrictValue P (F.nodeIntegralSupportData.z v)) (residueProjectivePoint ((s.1 :
            ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem fiber_reduction_prime_partition : fiberReductionPrimePartition := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, hsSpec⟩ hH hT
  obtain ⟨reductionDefect, reductionDefect_nonneg, hReduction5, hHeightGap⟩ := S.hScaleBound29.goodReduction F.nodeIntegralSupportData
  have hFrameSpec := totalRadius_cast_eq_mul F
  have hbound := scaled_max_abs_le_exp hs₂ hT
  have hAbsLe2 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have hAbsDiffLeExp v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := all_but_few_of_weighted_sum S reductionDefect (2 * (k * ρ) * F.degreeBudget3 S) S.η reductionDefect_nonneg
    S.hWeightPos6 fun t => (hReduction5 t).trans_eq <| by
      rw [hFrameSpec, sum_translated_degrees, F.H_eq_map_weight, TranslationFamily.degreeBudget3]
  obtain ⟨B₂, hB₂, h₂⟩ := all_but_few_not_dvd S s.2 T hs₂ (by exact_mod_cast hAbsLe2)
  obtain ⟨B₃, hBThreeBound, h₃⟩ := all_but_few_finset_forall S Finset.univ (2 * T) _ fun v _ =>
    all_but_few_not_dvd S (s.1 - N v * s.2) T (sub_ne_zero.2 (hsSpec v)) (by exact_mod_cast hAbsDiffLeExp v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at hBThreeBound
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.degreeBudget3 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have hPointBound := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hNeZeroMod v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have hPointSpec := (S.hSecond P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have hSupportEstimate := ClassWordReduction.dist_reduced_fiber_eval_sq_le F.nodeIntegralSupportData F.nodeEq P (b := 4 * (k * ρ) * S.η)
    (fun E' hEPrime hoff => ((hHeightGap P E' hEPrime).2 s hoff).trans <| by rw [hFrameSpec]; gcongr) hinj hunit
    hNeZeroMod
  exact ⟨hdvd, hinj, hNeZeroMod, Real.le_sqrt_of_sq_le hSupportEstimate⟩

end ArithBounds.CoordinateTranslation
