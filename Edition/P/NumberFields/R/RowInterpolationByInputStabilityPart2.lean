/- Reading edition
Uses the distance bound for interpolation at distinct residue points and frame
independence of norms to extend the row interpolation Gram estimate.
-/

import P.NumberFields.R.RowGramBoundByPairSupportReductionPart2
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace RowGramBoundOfExactInputs

variable {p : ℕ} [Fact p.Prime]

theorem residue_point_injective {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => residueProjectivePoint (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem residue_interp_dist_le_sum {W : PrimeCoordinates.ResidueClosureModel p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) :
    dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u s) (perfectFieldFiltration p
        (fun v => residueProjectivePoint (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := residue_point_injective hN
  refine (PrimeCoordinates.dist_supportFiberLimit_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem norm_eq2 [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ}
    (hR : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) {w w' : Matrix σ A (ResidueClosureWittVectors p)} (a : σ × Fin n →
        ℝ≥0) (hDataZ : Uniform2 (fun ω α => Z α ω))
    (hw : IsFrame2 w) (hw' : IsFrame2 w') : norm2 (ξ Z w a) = norm2 (ξ Z w' a) := by
  have h := hR.gram Z w a a hDataZ hw
  have h' := hR.gram Z w' a a hDataZ hw'
  rw [MetricCone2.inner_self] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (MetricCone2.normOf_nonneg _) (MetricCone2.normOf_nonneg _) two_ne_zero).1 h

end RowGramBoundOfExactInputs

open RowGramBoundOfExactInputs in
theorem row_gram_bound_of_exact_inputs : RowGramBoundOfExactInputs := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hDataZ hw hinj hI hN hs
  set z : ResidueClosureWittVectors p → W.M.F := fun t => ξ Z (inverseBasisMatrix top bot t w) a
  set X := norm2 (ξ Z w a)
  have hX : 0 ≤ X := MetricCone2.normOf_nonneg _
  have hzs : norm2 (z s) = X :=
    norm_eq2 hR Z a hDataZ (SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj s hw) hw
  have hex := hE Z w a top bot k N s hDataZ hw hinj hI hN hs
  have hd := residue_interp_dist_le_sum hN u (fun v => z (N v : ResidueClosureWittVectors p)) (wittResiduePoint s)
  have hip := inner_sub_le_norm_mul_dist (z s) (perfectFieldFiltration p (fun v => residueProjectivePoint (N v :
      ZMod p)) (fun v => z (N v : ResidueClosureWittVectors p)) (wittResiduePoint s))
    (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s))
  rw [inner_comm (z s), inner_comm (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : ResidueClosureWittVectors p))) = k * X ^ 2 - X * ∑ v,
      dist (u v) (z (N v : ResidueClosureWittVectors p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : ResidueClosureWittVectors p))) - pairedMassDifference κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold pairedMassDifference at hex ⊢
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
