/- Reading edition
Combines tangent Cramer bounds, rectangle matrix conditions, injective evaluation, order
enumeration and scaling estimates to construct the stage chain.
-/

import P.Arithmetic.S.SmallTangentAndLogSumStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (LeadingMinorPivotBounds)

theorem assemble_stage_construction (hq : TangentCramerBound) (hf : RectanglePlaceMatrixConditions)
    (hm : InjectiveFormEvaluation) (hc : RectangleOrderEnumeration) (hs : FieldConstantBoundFromGrowth) (hp : StageConstructionFromScaling) :
    StageChainConstructionAssembly := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK hDT hApproximation hKW
    hθ hT hDegLe21 hL hLattice13 hIndexJ hx hPhiInput
  have hx0 := hLattice13.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have hKLeW : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, kappa, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J hKLeW hDegLe21 hIndexJ) hx
  have hΦ := hf F _ K D W x J u kappa κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 hLattice13.dual hΦ hPhiInput
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u kappa κ₁ S ν L hk hs0 hK hDT
    hApproximation hKW hθ hT hDegLe21 hL hLattice13 hIndexJ hx hPhiInput (hq F s r g 𝓛 c x V A hL (by omega) hLattice13) hk' hν hL'

end ArithmeticCore.FixedDegree2
