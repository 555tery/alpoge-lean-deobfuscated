/- Reading edition
Proves approximation monotonicity and stability under centering, adapted changes of input
coordinates, and bounded perturbations of the target or approximating family.
-/

import P.Arithmetic.D.DegreeTransferReductionStatements
import P.PrimeCoordinates.T.ThreePointGenericFiberLifts
import P.Auxiliary.F.FiltrationTruncationGeometry

namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.ApproximationStability
open AuxiliaryTheory ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem approximation_mono2 : ApproximationMono := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hNotMem31 E hE => (h P hP hNotMem31 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem approximation_map_both : ApproximationCentering := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  rw [AuxiliaryTheory.PrimeCoordinates.Lift.reduce_centered]
  exact (Filtration2.dist_truncation_le (show AuxiliaryTheory.mass2 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans (h P hP hNotMem31 E hE)

theorem approximation_of_coordinate_laws (hV : wittCoordinateLaws) : ApproximationAdaptedTransfer := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVSpec, _, _, _, _, _, hVTail, _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => h P hP hNotMem31 E ?_⟩
  have := hVSpec _ Z' Z E (p - π) π hE (hVTail Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem approximation_change_target : ApproximationChangeTarget := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  have h1 : dist (A.restrictValue P y') (A.restrictValue P y) ≤ dist y' y := by
    simpa using (ArithmeticModel.lipschitz_reduce (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.restrictValue P y') (A.restrictValue P y) (w P E), h P hP hNotMem31 E hE]

theorem approximation_change_family : ApproximationChangeFamily := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hNotMem31 E hE => ?_⟩
  linarith [dist_triangle (A.restrictValue P y) (w P E) (w' P E), h P hP hNotMem31 E hE, hw P hP E hE.1]

theorem approximation_mono_of_combined_laws : ApproximationMonoReduction := fun _ _ => approximation_mono2
theorem map_both_of_combined_laws : ApproximationCenteringReduction := fun _ _ => approximation_map_both
theorem coordinate_approx_of_combined_laws : AdaptedApproximationReduction := fun hV _ => approximation_of_coordinate_laws hV
theorem change_target_of_combined_laws : ApproximationChangeTargetReduction := fun _ _ => approximation_change_target
theorem change_family_of_combined_laws : ApproximationChangeFamilyReduction := fun _ _ => approximation_change_family

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.ApproximationStability
