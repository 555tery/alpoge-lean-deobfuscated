/- Reading edition
Combines partition, unit equation, lattice and periodicity hypotheses into assembled
statements on unit equations and exponential polynomial bounds. Each result packages
previously established components into a single higher-level consequence.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem unit_equation_assembly (hN : BoundedFormHeightFiniteness) (hP : FinitePlaceSupportOfUnitProducts) (hU :
    UnitSumFinitenessOfHeightBound)
    (hB : RatioFinitenessOfUnitSums) (hV : MinimalZeroSumDecomposition) (hC : CosetEquationAndClosureLaws)
    (hA : ExponentialZerosOfFiniteRatios) : ExponentialZerosOfSubspaceBound :=
  fun exists_bound4 => hA hV (hB hP (hU exists_bound4 hN)) hC

theorem vanishing_partition_bound (A : ℕ → ℕ → ℕ) (hV : MinimalZeroSumDecomposition)
    (hU : NormalizedHeightBoundReduction A) (hA : PartitionBoundOfNormalizedHeight A) : PartitionBoundOfUnitHeightBound A :=
  fun exists_bound4 => hA hV (hU exists_bound4)

theorem exponential_polynomial_bound_assembly (A : ℕ → ℕ) (hMainBound2 : BoundedRationalImageDenominator) (hCF :
    BoundedRationalImageEquations)
    (hRpowLe : IntegerImageOfRationalImageBounds) (hTwoPLe : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hTowerMono : PrimeExponentBoundsOfHeightBound A) (hPointwise3 : BlockwiseExponentReduction) (hBounds :
        SystemExponentBoundOfBlockReduction A)
    (hAs : SolutionBoundOfExponentBound A) : ExplicitPrimePowerBoundReduction A :=
  fun hDataZ => hAs (hBounds (hRpowLe hMainBound2 hCF) hTwoPLe hV (hTowerMono hDataZ) hPointwise3) (hRpowLe hMainBound2 hCF)

theorem exponential_polynomial_bound_all (hMainBound2 : BoundedRationalImageDenominator) (hCF : BoundedRationalImageEquations)
    (hRpowLe : IntegerImageOfRationalImageBounds) (hTwoPLe : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hTowerMono : ∀ A, PrimeExponentBoundsOfHeightBound A) (hPointwise3 : BlockwiseExponentReduction) (hBounds : ∀ A,
        SystemExponentBoundOfBlockReduction A)
    (hAs : ∀ A, SolutionBoundOfExponentBound A) : PrimePowerBoundOfHeightEstimates := by
  intro hDataZ
  choose A hA using hDataZ
  exact ⟨mixedSystemSolutionBound A, exponential_polynomial_bound_assembly A hMainBound2 hCF hRpowLe hTwoPLe hV
      (hTowerMono A) hPointwise3 (hBounds A)
    (hAs A) hA⟩

theorem exponential_polynomial_extended (hMainBound2 : BoundedRationalImageDenominator) (hCF : BoundedRationalImageEquations)
    (hRpowLe : IntegerImageOfRationalImageBounds) (hTwoPLe : FactorialPeriodPowerCongruence) (hV : MinimalZeroSumDecomposition)
    (hTowerMono : ∀ A, PrimeExponentBoundsOfHeightBound A) (hPointwise3 : BlockwiseExponentReduction) (hBounds : ∀ A,
        SystemExponentBoundOfBlockReduction A)
    (hAs : ∀ A, SolutionBoundOfExponentBound A) (hS : SolvabilityOfComputableSolutionBound) (hBC : PrimePowerBoundComputability) :
    PrimePowerSolvabilityReduction := by
  rintro ⟨A, hCeilBound3, hA⟩
  exact hS (fun x => mixedSystemSolutionBound A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A hCeilBound3)
    (exponential_polynomial_bound_assembly A hMainBound2 hCF hRpowLe hTwoPLe hV (hTowerMono A) hPointwise3 (hBounds A) (hAs A) hA)

theorem subspace_full_assembly (hN : BoundedFormHeightFiniteness) (hP : FinitePlaceSupportOfUnitProducts) (hU :
    UnitSumFinitenessOfHeightBound)
    (hB : RatioFinitenessOfUnitSums) (hV : MinimalZeroSumDecomposition) (hC : CosetEquationAndClosureLaws)
    (hA : ExponentialZerosOfFiniteRatios) (hA3 : ExponentialSumClosureLaws) (hW : MatrixExpansionOfClosureLaws) :
    MatrixProductZerosOfSubspaceBound := by
  intro exists_bound4 K _ _ N k m B A G hAConditions
  have hE := unit_equation_assembly hN hP hU hB hV hC hA exists_bound4
  have hLevelSet : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [hLevelSet]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW hA3 K N k B A hAConditions (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => interleavedMatrixPowerProduct B A n x.1 x.2) (G l) = 0}
      = {n | exponentialSum a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end ArithmeticCore.Roth2.Subspace2
