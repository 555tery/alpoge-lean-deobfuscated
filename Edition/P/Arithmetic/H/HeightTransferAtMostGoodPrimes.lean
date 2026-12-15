/- Reading edition
Establishes simultaneous reduction estimates for two bounded elements outside a controlled
set of primes and supplies the corresponding implication from coordinate and limit laws.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.S.SummedFiltrationCertificates
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog

open scoped NNReal BigOperators
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.HeightTransfer2
open ArithmeticCore.E ArithmeticCore.E.DegreeCompatible AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

theorem transfer : HeightTransfer2 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨hYAdmissible, ly, hYBound⟩ := hy
  obtain ⟨hEqvMono, hLastLe, hYAux⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.mapVector P y y' with hB
  have hsum := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly.height_add_le d S.hA S.one_le hYAdmissible hEqvMono ly hLastLe B
  have hD0 := d.D_nonneg (hYAdmissible.box hEqvMono)
  have hη := S.inv_sq_pos
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.mapVector P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimeBlockPartition.half_le_log_prime P.2
    nlinarith
  refine ⟨B, ?_, fun P hP hPCond => ?_⟩
  · unfold FrobeniusData.levelBounds3
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.mapVector P y y' ≤ S.η := not_lt.1 fun h => hPCond (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := grid_bounded_one_iff_integer_step.2 ly
    have hIff := grid_bounded_one_iff_integer_step.2 hLastLe
    obtain ⟨h1, h2⟩ := d.reduce_dist_sq_and_inner_le one_pos hYAdmissible hEqvMono my hIff P
    have c0 := ArithmeticModel.map_vector_nonneg P y y'
    have hResNonneg : (0 : ℝ) ≤ S.depth5 := Nat.cast_nonneg _
    have hProdNonneg : 0 ≤ 8 * (S.depth5 : ℝ) * S.η := by positivity
    have hSqEq : S.translateWitt ^ 2 = 8 * (S.depth5 : ℝ) * S.η := Real.sq_sqrt hProdNonneg
    have hSqrtNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
    have key : 8 * (S.depth5 : ℝ) * A.mapVector P y y' ≤ 8 * (S.depth5 : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [MetricCone.pairing2, ArithmeticModel.norm_reduce] at h2'
    have d0 := dist_nonneg (x := A.restrictValue P y) (y := A.restrictValue P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.restrictValue P (y ⊞₂ y')) (A.restrictValue P y ⊞₂ A.restrictValue P y')
          = √(dist (A.restrictValue P (y ⊞₂ y')) (A.restrictValue P y ⊞₂ A.restrictValue P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.depth5 : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.translateWitt := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.restrictValue P y) (A.restrictValue P y') ^ 2 + S.translateWitt ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hSqrtNonneg]
    · nlinarith

theorem height_transfer_of_combined_laws : HeightTransferReduction := fun _ _ => transfer

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.HeightTransfer2
