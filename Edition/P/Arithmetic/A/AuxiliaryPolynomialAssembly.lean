/- Reading edition
Combines Witt filtration estimates, chart substitutions, weight tail bounds, window
counting, and staged kernel existence with additional hypotheses to establish the
auxiliary polynomial result.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem chart_tail_bounds_of_components (hN : ChartWeightNormalization p) (hU : ChartWeightUpperTailBound p) (hL : ChartWeightLowerTailBound p) : ChartWeightSeriesBounds p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hXCond, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hXCond, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem auxiliary_polynomials_of_components (hB : SlopedWittFiltrationProperties p) (hT : FilteredTaylorEstimate) (hTop : WittCoeffFormulaOfTaylorEstimate p)
    (hC : ChartPolynomialFiltrationProperties p K) (hH : ImplicitExpansionOfFiltrationInputs p K) (hE : ChartBoundsOfPolynomialFiltration p K) (hLog : ChartNormalizationProperties p K)
    (hDataZ : PowerSubstitutionPreservesFiltration p K) (hN : ChartWeightNormalization p) (hU : ChartWeightUpperTailBound p) (hL : ChartWeightLowerTailBound p)
    (hPrimeCond2 : WindowCountingOfTailBounds p) (hK : StagedCommonKernelExistence K) (hX : ChartTreeEvaluationIdentity p K) (hA : AuxiliaryPolynomialsReduction p K) :
    AuxiliaryPolynomials p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog hDataZ (hPrimeCond2 (chart_tail_bounds_of_components p hN hU hL)) hK hX

end ArithmeticCore.UniformSelection.AuxVar
