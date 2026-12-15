/- Reading edition
Uses the coordinate laws to derive an intermediate transfer estimate and then applies it
to an additional action parameter with the same exceptional prime bound.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.ActionTransfer
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem action_estimate_of_coordinate_laws : UniformRenamingApproxReduction := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVComponent, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 g E hE => ?_⟩
  have hRenameInv : renameFamily2 g⁻¹ (renameFamily2 g Z) = Z := funext fun α => PrimeCoordinates.RenamingInvariance.rename_inv_rename g (Z α)
  have hTransported : ModApprox ((P : ℕ) ^ n) Z (fun α => rename2 g⁻¹ (E α)) p := by
    have := hVComponent _ (renameFamily2 g Z) E p hE (fun α => (hL α).rename2 g) g⁻¹
    rwa [hRenameInv] at this
  have hRenameInverseCancel : (fun α => rename2 g (rename2 g⁻¹ (E α))) = E := funext fun α => by
    simpa using PrimeCoordinates.RenamingInvariance.rename_inv_rename g⁻¹ (E α)
  have key := hw P hP (fun α => rename2 g⁻¹ (E α)) g hTransported.1
  rw [hRenameInverseCancel] at key
  have hReduceEquiv : A.restrictValue P (g • y) = g • A.restrictValue P y := ArithmeticModel.reduce_action P g y
  rw [← key, hReduceEquiv, dist_smul]
  exact hT P hP hNotMem31 _ hTransported

theorem action_transfer_of_estimate : ActionTransferReduction := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP hNotMem31 E hE => h' P hP hNotMem31 g E hE⟩

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.ActionTransfer
