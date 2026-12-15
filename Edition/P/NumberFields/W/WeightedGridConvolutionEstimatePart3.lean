/- Reading edition
Combines the dyadic convolution bound with the grid sum formula and logarithmic
summability to derive a weighted convolution inequality with error 24R log(2R/δ) times e.
-/

import P.NumberFields.L.LiftedConvolutionEstimateConditionsPart3
import P.Auxiliary.G.GridConvolutionPrimeCorrection
import P.Auxiliary.G.GridFiltrationConvolution

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace WeightedGridConvolutionBound
variable {A : LocalExpansionData}

theorem liftedConvolution_isGrowthFunction (good : GrowthFunctionLatticeLaws) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.Generated (Y j) ∧ A.Generated (Z j)) (i : ℤ) : LocalLiftPair.Good (liftedConvolution r Y Z i) := by
  have hIccNonempty : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold liftedConvolution LatticeConvolution.conv
  rw [← Finset.sup'_eq_sup hIccNonempty]
  exact Finset.sup'_induction hIccNonempty _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem has_sum_weighted_convolution_defect (good : GrowthFunctionLatticeLaws) (clippedFloor : MapVectorGridSumFormula) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.mapVector ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((liftedConvolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((liftedConvolution_isGrowthFunction good (fun _ => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩) i).fin.summable_weight_mul_toReal
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [clippedFloor A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end WeightedGridConvolutionBound

open WeightedGridConvolutionBound in
theorem grid_bound_of_dyadic_and_grid_sum (good : GrowthFunctionLatticeLaws) (hGood19 : DyadicLiftedConvolutionBound) (clippedFloor : MapVectorGridSumFormula) : WeightedGridConvolutionBound := by
  intro A y z δ R hδ hR compatibility_of_successive_data hFixedPair hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.sample_bounds_and_top hδ le_rfl
  obtain ⟨hzLe, hz'⟩ := hz.sample_bounds_and_top hδ le_rfl
  obtain ⟨q, hq, hqBound⟩ := exists_dyadic_cover_log_bound ((one_le_div hδ).2 hR)
  have hMain := hGood19 A hY hzLe hq (hy'.trans hz'.symm) (fun _ => ⟨compatibility_of_successive_data.2 _, hFixedPair.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have hMulLe := mul_le_mul_of_nonneg_left hMain hδ.le
  simp only [(has_sum_weighted_convolution_defect good clippedFloor hδ compatibility_of_successive_data hFixedPair hy hz hw).tsum_eq, hy.box_step_eq_iSup_int hδ hz]
  simp only [LatticeConvolution.conv, mul_sub, mul_add] at hMulLe
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.LiftedConvolution
