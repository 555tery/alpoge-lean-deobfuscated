/- Reading edition
Bounds the embedding mass of a pluricanonical form integral at every place by building
measurable integrable majorants over fibres of a transcendental coordinate, concluding the
mass is finite.
-/

import P.SurfaceInequalities.P.PluricanonicalPowerSumEstimates

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open scoped ENNReal NNReal TensorProduct

namespace FiniteMassBound
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def truncatedEmbeddingFibreMass (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma lossWeight_measurable_integrable (point_bound_inputs : CurveFoundationInputs) (hK : IsFunctionField2 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (truncatedEmbeddingFibreMass σ t (d a) a R) ∧ ∫⁻ T, truncatedEmbeddingFibreMass σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : truncatedEmbeddingFibreMass σ t (d a) a R = 0 := by
      funext T; simp [truncatedEmbeddingFibreMass, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := point_bound_inputs.measureBound E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (truncatedEmbeddingFibreMass σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma exists_integrable_majorant (point_bound_inputs : CurveFoundationInputs) (hK : IsFunctionField2 E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • power2 E m (D E K t) ∈ pluriformsOn2 E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : embeddingsOver K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : embeddingsOver K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := chart2 point_bound_inputs hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := exists_embedding_rpow_bound_of_sum σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : integralClosureAdjoin E u => lossWeight_measurable_integrable point_bound_inputs hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, truncatedEmbeddingFibreMass σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end FiniteMassBound

open FiniteMassBound in
theorem FiniteMassBound : FiniteMassFromInputs := by
  intro point_bound_inputs E K _ _ _ _ hK d t m ht hBasicBound hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨hOneLe11, pairedRowProduct, hOneLeF, hI1, hs1, hb1⟩ := exists_integrable_majorant point_bound_inputs hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, BinaryField, hNormSq, hI2, hSqrtLe4, hb2⟩ := exists_integrable_majorant point_bound_inputs hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have hPoint4 : ∀ T, (∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ pairedRowProduct T + BinaryField T := by
    intro T
    rw [← hs1, ← hSqrtLe4, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc embeddingMass σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, pairedRowProduct T + BinaryField T := lintegral_mono hPoint4
    _ = (∫⁻ T, pairedRowProduct T) + ∫⁻ T, BinaryField T := lintegral_add_left hOneLeF _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
