/- Reading edition
Bounds squared convolution distance and the increase in the Gram value by 4R and 2R times
the absolute difference integral, respectively.
-/

import P.NumberFields.I.IntegerStepBoxDefectConditionsPart3

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Box
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ReductionDistanceGramBounds

def reductionConvolutionL1 (A : LocalExpansionData) (P : A.pairConsistencyIndicator) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂Filtration2.jointMeasure (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z)

theorem dist_sq_and_gram_le_reduction_l1 (A : LocalExpansionData) (P : A.pairConsistencyIndicator) {y z : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    dist (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) ^ 2 ≤ 4 * R * reductionConvolutionL1 A P y z ∧
      pairing2 (A.restrictValue P y) (A.restrictValue P z) - pairing2 y z ≤ 2 * R * reductionConvolutionL1 A P y z := by
  have my : GridBounded y 1 R := grid_bounded_one_iff_integer_step.2 hy
  have hzGrid : GridBounded z 1 R := grid_bounded_one_iff_integer_step.2 hz
  have hSumGrid : GridBounded (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos hzGrid
  have m₁ : GridBounded (A.restrictValue P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    grid_bounded_one_iff_integer_step.2 (A.bounded_by_reduce P (grid_bounded_one_iff_integer_step.1 hSumGrid))
  have m₂ : GridBounded (A.restrictValue P y ⊞₂ A.restrictValue P z) 1 ((R : ℝ) + R) :=
    (grid_bounded_one_iff_integer_step.2 (A.bounded_by_reduce P hy)).box one_pos (grid_bounded_one_iff_integer_step.2 (A.bounded_by_reduce P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := Filtration2.dist_sq_and_norm_sq_sub_le m₁.bounded2 m₂.bounded2
  rw [normOf_box_sq, A.norm_reduce P, A.norm_reduce P, A.norm_reduce P, normOf_box_sq] at h₂
  unfold reductionConvolutionL1
  constructor <;> linarith

end ReductionDistanceGramBounds

open ReductionDistanceGramBounds in
theorem reduction_bounds_of_l1_bound (l1 : ReductionConvolutionL1Bound) : ReductionDistanceGramBounds := by
  intro A y z R _ hFinFamily hPartition hy hz
  have hLocalGridBound := fun (P : Nat.Primes) (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)) => l1 A y z R P s hFinFamily hPartition hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.inner_le_inner_reduce P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.restrictValue ⟨P, τ⟩ (y ⊞₂ z)) (A.restrictValue ⟨P, τ⟩ y ⊞₂ A.restrictValue ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * reductionConvolutionL1 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (dist_sq_and_gram_le_reduction_l1 A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, reductionConvolutionL1 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.mapVector P y z)) := mul_le_mul_of_nonneg_left (hLocalGridBound P s) (by positivity)
      _ = A.dim * (8 * R * A.B.mapVector P y z) := by ring
  · calc ∑ τ ∈ s, (pairing2 (A.restrictValue ⟨P, τ⟩ y) (A.restrictValue ⟨P, τ⟩ z) - pairing2 y z)
        ≤ ∑ τ ∈ s, 2 * R * reductionConvolutionL1 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (dist_sq_and_gram_le_reduction_l1 A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, reductionConvolutionL1 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.mapVector P y z)) := mul_le_mul_of_nonneg_left (hLocalGridBound P s) (by positivity)
      _ = A.dim * (4 * R * A.B.mapVector P y z) := by ring

end ArithmeticCore.NumberFields.BoxEstimates.Box
