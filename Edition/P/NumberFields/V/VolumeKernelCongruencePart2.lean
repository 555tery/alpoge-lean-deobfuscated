/- Reading edition
Derives from congruence of local defects that the τ term, and hence the volume, depends
only on the restriction of a matrix to the given submodule.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem volume_congr_of_local_congr : LocalDefectCongr → VolumeCongr := by
  intro congr A ι κ _ _ t t' S h
  have hValueEq : A.B.tau2 t S = A.B.tau2 t' S := by
    unfold ArithmeticModel2.tau2
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold mapDegreeDefect2
  rw [MatrixAndDegreeTheory.inf_ker_eq_of_le_ker_sub h, MatrixAndDegreeTheory.map_eq_of_le_ker_sub h, hValueEq]

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
