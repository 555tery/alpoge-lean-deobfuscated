/- Reading edition
Expresses a sheared coordinate pair through an integer matrix and uses its action on Witt
rows to derive the affine torus approximation.
-/

import P.NumberFields.W.WittProductApproximationReductionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace AffineTorusApproximationReduction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def pairShearMatrix (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem shearedPair_eq_matrix_transform (Z X : SampleDomain → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    shearedPair Z X z = fun α ω => ∑ β, ((pairShearMatrix (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * shearedPair Z X 0 β ω := by
  funext α ω
  cases α <;> simp [shearedPair, pairShearMatrix]
  ring

omit [Fact p.Prime] in
theorem nondegenerate_pair_of_nondegenerate_zero {Z X : SampleDomain → ZMod (p ^ n)} (h : Uniform2 fun ω b =>
    shearedPair Z X 0 b ω) (z : ZMod (p ^ n)) :
    Uniform2 fun ω b => shearedPair Z X z b ω :=
  h.of_same_fibers fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, shearedPair, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem isFrame_of_false_coeff_ne_zero {w : Matrix Unit Bool (ResidueClosureWittVectors p)} (h :
    (w () false).coeff 0 ≠ 0) : IsFrame2 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem is_frame_pair_row2 (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) :=
  isFrame_of_false_coeff_ne_zero (by simp [pairRow])

omit [NeZero p] in
theorem residueBasisMatrix_mul_pairShear (r : ℤ) (s : ResidueClosureWittVectors p) :
    pairRow s * (pairShearMatrix r).map (Int.cast : ℤ → ResidueClosureWittVectors p) = pairRow ((r :
        ResidueClosureWittVectors p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, pairRow, pairShearMatrix]
  ring

end AffineTorusApproximationReduction

open AffineTorusApproximationReduction in
theorem affine_torus_approx_of_column_compat : AffineTorusApproximationReduction := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have hU2 := nondegenerate_pair_of_nondegenerate_zero hU z
  have pull : ∀ s, ξ (shearedPair Z X z) (pairRow s) a = ξ (shearedPair Z X 0) (pairRow ((z.val :
      ResidueClosureWittVectors p) + s)) a := by
    intro s
    have e := hF.pull (shearedPair Z X 0) (pairShearMatrix (z.val : ℤ)) (pairRow s) a hU
      (by rw [shearedPair_eq_matrix_transform Z X z] at hU2; exact hU2) (is_frame_pair_row2 s)
    rw [← shearedPair_eq_matrix_transform, residueBasisMatrix_mul_pairShear] at e
    simpa using e
  have hframe : IsFrame2 (scaleWittColumn false t (pairRow (y - (z.val : ResidueClosureWittVectors p)))) :=
    isFrame_of_false_coeff_ne_zero (by simp [scaleWittColumn, pairRow])
  have e1 : ξ (shearedPair Z X 0) (pairRow y) a = ξ (shearedPair Z X z) (pairRow (y - (z.val : ResidueClosureWittVectors p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (shearedPair Z X 0) (pairRow ((z.val : ResidueClosureWittVectors p) + WittVector.teichmuller p ((t⁻¹ :
      (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
      (y - (z.val : ResidueClosureWittVectors p)))) a = ξ (shearedPair Z X z) (scaleWittColumn false t (pairRow (y -
          (z.val : ResidueClosureWittVectors p)))) a := by
    rw [← pull, ← hF.unit (shearedPair Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) :
        PrimeFieldClosure p)) hU2 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [scaleWittColumn, pairRow, ← mul_assoc, ← map_mul]
    · simp [scaleWittColumn, pairRow]
  have h := (hL z).2 _ a t (is_frame_pair_row2 (y - (z.val : ResidueClosureWittVectors p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end ArithmeticCore.NumberFields.AuxiliaryEstimates
