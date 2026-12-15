/- Reading edition
Specializes the pointed differential height bound to the empty family of marked points to
obtain the uniform differential height bound.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData

theorem uniform_differential_of_empty_marking : UniformDifferentialOfEmptyMarking := by
  intro g r ε B hIntegral42 F E _ _ _ _ _ hr A S hReduction hReductionBound m hm
  obtain ⟨χ', -, hle⟩ := hIntegral42 F E hr A Fin.elim0 S hReduction (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, hSpan, hsmooth⟩ := hReductionBound w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, hSpan, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, hSpan⟩, h0, hMass⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using hSpan⟩, h0, hMass⟩
  · obtain ⟨⟨hneg, hSpan⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using hSpan⟩, h0, hint⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
