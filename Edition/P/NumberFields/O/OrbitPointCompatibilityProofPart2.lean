/- Reading edition
Proves transitivity of compatibility at a fixed p-adic level and uses word approximations
to show orbit points agree on compatible coordinate vectors with vanishing zeroth entry.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitPointCompatInvariance

theorem compatible_order_trans {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittCoordinates3 p} (huv : u.CompatibleOrder n v)
    (hvw : v.CompatibleOrder n w) : u.CompatibleOrder n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end OrbitPointCompatInvariance

theorem orbitPoint_eq_of_compatible : OrbitPointCompatInvariance := by
  intro baseParam hExistence p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hExistence p m w hw
  exact (baseParam p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (OrbitPointCompatInvariance.compatible_order_trans huw hc))

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
