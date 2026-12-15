/- Reading edition
Combines successive section degree estimates with evaluation volume bounds and sums
restricted Laurent volume corrections over the steps of a bounded filtration.
-/

module

public import P.Auxiliary.F.FrobeniusLiftLocalDefectBounds
public import P.Auxiliary.H.HeightBoundsForShiftAndEvaluationMaps

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace IntegralEvaluation
open ArithmeticModel LocalModels
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ} (ν :
    LocalPointData A) {𝔓 : Fin k → Finset Nat.Primes}

theorem combined_span_mono (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.adjustedDegree2 ν (E.product_le_sections (j + 1)) - d.adjustedDegree2 ν (E.product_le_sections j) +
        FiniteRankModel.size2 (E.product_le_sections j) * ht p - 2 * sizeLogCost (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ ((E.eval2 (intPairToRat p)).step (E.degree2 - j))
        ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.volume3 (E.product_le_sections (j + 1)) (evalRow p (j + 1)) ≤ d.adjustedDegree2 ν ((E.eval2
          (intPairToRat p)).step (E.degree2 - j)) := by
  classical
  have volume3 := d.adjustedDegree_add_defects_le_volume ν (evalRow p (j + 1)) (generated_sections_of_finite_basic _ E.fin
      (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := adjusted_degree_shift_matrix_le d ν hc (generated_sections_of_finite_basic _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (local_defect_lower_bound2 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, eval_kernel_eq_shift_image E hp, eval_image_eq_step E hp] at volume3
  simp only [eval_image_eq_step E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).mean2) * padicValInt ℓ (E.u v p) * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step
            (E.degree2 - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem val_sum_le_log_card (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.degree2, d.volume3 (E.product_le_sections (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) + V j + 3 * sizeLogCost (4 * E.degree2 + 1)) :
    d.adjustedDegree2 ν (E.product_le_sections (2 * E.degree2)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
      (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * ∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.degree2 ^ 2 * Real.log (2 * E.degree2) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.degree2), V j -
      d.adjustedD ν (E.eval2 (intPairToRat p)) := by
  have int := supportFiltration_eval_boundedBy E hp
  set y := E.eval2 (intPairToRat p)
  set L := ∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ (y.step (E.degree2 - j))
    ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.degree2), ((d.adjustedDegree2 ν (E.product_le_sections (j + 1)) -
      d.adjustedDegree2 ν (E.product_le_sections j)) +
      ht p * (FiniteRankModel.size2 (E.product_le_sections j) - j * FiniteRankModel.size2 (y.step (E.degree2 -
          j))) + FiniteRankModel.size2 (y.step (E.degree2 - j)) * L -
      5 * sizeLogCost (4 * E.degree2 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.degree2), (b j + V j + d.adjustedDegree2 ν
          (y.step (E.degree2 - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [combined_span_mono d E ν hc hp hd hν j, hV j hj, sizeLogCost_mono (show 2 * j + 1 ≤ 4 * E.degree2 + 1 by omega)]
  have hSumEq : ∑ j ∈ Finset.range (2 * E.degree2), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [localValuationPairing, local_b_eq_sum_height ℓ int _ ((A.pl ℓ).center_properties _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_sum_range_reverse _ fun a => A.localHeight ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.degree2), d.adjustedDegree2 ν (y.step (E.degree2 - j)) = -d.adjustedD ν y := by
    rw [d.adjustedD_eq_neg_sum ν (finite_basic_data_fiber _ E.fin _) int, neg_neg, sum_Ioc_eq_sum_range_reverse _ fun a =>
        d.adjustedDegree2 ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * sizeLogCost _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.adjustedDegree2 ν (E.product_le_sections j),
      SubmoduleModel.Sub.eq_of_isEmpty (E.product_le_sections 0) ⊥, d.adjustedDegree_bot,
    sum_section_dim_sub_eq_norm_sq_sub E hp, sum_rank_steps_eq int, hSumEq, height, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at steps
  linarith [tower_error_le E.degree2]

theorem eval_volume_le (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) {j : ℕ} (hj : j < 2 * E.degree2) :
    d.volume3 (E.product_le_sections (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) + 0 + 3 * sizeLogCost (4 * E.degree2 + 1) := by
  have volume3 := volume_eval_row_le_height d hc (generated_sections_of_finite_basic _ E.fin (j + 1))
  rw [eval_image_eq_step E hp] at volume3
  linarith [sizeLogCost_mono (show j + 2 ≤ 4 * E.degree2 + 1 by omega), sizeLogCost_nonneg (4 * E.degree2 + 1)]

theorem eval_volume_le_with_laurent (hp : E.IsAdapted (intPairToRat p)) {v : Fin k} (hWitness : E.mappedLift v =
    1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.degree2) :
    d.volume3 (E.product_le_sections (j + 1)) (evalRow p (j + 1)) ≤ j * ht p * FiniteRankModel.size2 ((E.eval2
        (intPairToRat p)).step (E.degree2 - j)) +
      (d.restrictedVolume (stepTensor (E.z v) (E.R v)) (laurentEvaluation (p.2 / p.1) (E.R v))
          ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) -
        FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * sizeLogCost (4 * E.degree2 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralSupportData.u, hWitness] using u_ne_zero_of_adapted E hp v
  have range : E.R v ≤ E.degree2 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have volume3 := volume_eval_row_le_laurent_bound d h₀ h (E.fin v) (E.int v) (generated_sections_of_finite_basic _ E.fin
      (j + 1)) (sections_le_step_sum_of_identity E hWitness _)
  rw [eval_image_eq_step E hp] at volume3
  linarith [sizeLogCost_mono (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.degree2 + 1 by omega)]

theorem sum_restrictedVolume_sub_eq_correction {y : A.M.F} {R' : ℕ} (hy : IsIntegerStep y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step (R' - j)) -
      FiniteRankModel.size2 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.laurentVolumeCorrection y z R' R x - (R' + y.mean2) * ((R - z.mean2) * Real.log |(x : ℝ)|) := by
  rw [DegreeTheory.laurentVolumeCorrection, sum_Ioc_eq_sum_range_reverse _ fun a =>
      d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step a) -
    FiniteRankModel.size2 (y.step a) * (z.mean2 * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_rank_steps_eq hy]
  ring

end IntegralEvaluation
end AuxiliaryTheory
