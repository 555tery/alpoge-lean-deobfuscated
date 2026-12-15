/- Reading edition
Combines the proved upper bounds, rank inequality, family constructions and lower bounds
for stabilizers and pencils to deduce independence of torsion second derivative sums from
rank bounds.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

theorem independent_sums_from_steps (hS : WeierstrassPFourthPowerSum) (hT : SecondDerivSumUpperBoundStep)
    (hI : RankBoundStep) (hF : IndependentFamilyCriterionStep) (hB : StabilizerLineFamilies) (hC : PencilSingletonFamilies)
    (hBD : LineSumLowerBoundStep) (hCD : BasisSingletonLowerBoundStep) (hBC : StabilizerIndependenceStep) (hCReal :
        PencilIndependenceStep) :
    IndependentSumsFromRankBound := by
  intro hLinearSolution hLogLeS p _ Λ A hp hReductionBound hUpper hLatticeNorm
  have hFAuxiliary := hF (hI hLinearSolution) (hT hLogLeS hS)
  rcases hUpper with ⟨ν, hν, rfl⟩ | ⟨J, hIndexJ, rfl⟩
  · exact hBC hFAuxiliary hB (hBD hLogLeS hS) p Λ ν hp hReductionBound hν fun μ hμ h => hLatticeNorm μ hμ h
  · exact hCReal hFAuxiliary hC (hCD hLogLeS hS) p Λ J hp hReductionBound hIndexJ

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
