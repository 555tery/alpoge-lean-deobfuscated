/- Reading edition
Extends invariance under left multiplication by a matrix with unit determinant from the
identity frame to arbitrary frames using transport and controlled approximation.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LeftInvarianceOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_of_is_unit_det {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (ResidueClosureWittVectors p))
    (hM : IsUnit M.det) : IsFrame2 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_forall_controlled_approx (hStatement : FiltrationApproximationLaws) {M : FiniteRankModel.{0}
    (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F}
    (h : ∀ ε > 0, ControlledApprox x y ε) : x = y := by
  have hx : HasGeometricApproximation p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using CoordinateModels.ControlledApprox.refl2 x le_rfl⟩
  have hy : HasGeometricApproximation p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hStatement p M (fun _ => x)).2.1 x y hx hy

end LeftInvarianceOfTransport

open LeftInvarianceOfTransport in
theorem left_invariance_of_transport : LeftInvarianceOfTransport := by
  intro hStatement p _ _ W n ζ ξ κ _ _ _ hCompat hT σ _ _ M a hM hbase A _ _ Z w hwInterp hw
  obtain ⟨E, hE, hESpec⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) hwInterp hw
    (fun b => by cases b
                 · exact is_frame_of_is_unit_det 1 (by simp)
                 · exact is_frame_of_is_unit_det M hM)
  have hXiEq : ξ E M a = ξ E 1 a := (hbase E hE).trans (hCompat.base E a hE).symm
  refine eq_of_forall_controlled_approx hStatement fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := hESpec (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [hXiEq] at top
  simpa using (top.symm.trans bot)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
