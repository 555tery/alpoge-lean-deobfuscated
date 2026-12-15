/- Reading edition
Defines quantitative bounds for torsion, reduction, specialization equations, arithmetic
actions and number field extensions, together with implications assembling these
estimates.
-/

module
public import P.Consequences.B.BoundedSpecialisationFrameData

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta
variable (G G' : ℕ → ℕ)

def BoundedPowerActionAnnihilator : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : ProjectiveGroupCoords law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      isDivisibleSubgroup (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, coprimeToCyclotomic Φ ∧ BoundedIntPolynomial (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def BoundedTorsionReductionAnnihilator : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∀ O : ValuationSubring S.E, S.IntegralGroupLaw O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → isFrobeniusLift O q σ → ∃ Φ : Polynomial ℤ, coprimeToCyclotomic Φ ∧
      BoundedIntPolynomial (G g) Φ ∧ ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.reducesTo2 O (Polynomial.aeval (S.act2 σ) Φ u) 0

def BoundedTorsionCoordinates : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∃ V : Finset S.E, BoundedExceptionalSet (G g) V ∧
    ∀ (m : ℕ) (u : S.G.RationalPoint2 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.Has2 y → y b = 1 → ∀ l, y l ∈ V

def BoundedGoodReductionSet : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∃ V : Finset S.E, BoundedExceptionalSet (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.IntegralGroupLaw O

def BoundedPrimeAndFrobeniusLift : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    BoundedExceptionalSet g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ isFrobeniusLift O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, isFrobeniusLift O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def BoundedSpecializationEquations : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, AlgOfSize2 g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), BoundedExceptionalSet (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ SpecializesPolynomialRelations E w x

def SpecialisationSizeBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 K) o ξ T,
    S.r + 1 ≤ g → S.PointOfSize g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → ImportedGeneralCase (G g) W T' w →
    ∀ (η : S.G.RationalPoint2 Ω) (y : S.G.RationalPoint2 S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.Has2 (fun l => aeval W (q l)) → y.Has2 (fun l => aeval w (q l)) → η.Has2 b →
      (∀ l, AlgOfSize2 g (fun t : T' => W t) (b l)) → y ∈ S.specialisations P → P.Specialises2 S.E η

def BoundedUniformFrameExistence : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω]
      [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T,
    S.PointOfSize g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.SpecialisationSubgroupData (G g) P o ξ T)

def BoundedPolynomialMapModuloSubgroup : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∀ (L : Type) [Field L]
      [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.RationalPoint2 L) o b T (H : AddSubgroup (S.G.RationalPoint2 S.E)), S.PointOfSize g δ o b T → S.specialisations δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.InChart2 o e → (0 : S.G.RationalPoint2 S.E).Has2 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      BoundedExceptionalSet (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.RationalPoint2 S.E) x, p.Has2 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.RationalPoint2 S.E,
        p'.Has2 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).Has2 y → y o = 1 → eval y (f o) ≠ 0 → p'.Has2 fun l => eval y (f l)

def BoundedArithmeticDifferencePolynomial : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∀ (Ω : Type) [Field Ω]
      [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T (Ψ : S.SpecialisationSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), BoundedExceptionalSet (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ coprimeToCyclotomic Φ ∧ BoundedIntPolynomial (G g) Φ ∧
      ∀ (x : S.G.RationalPoint2 S.E) w (n : ℕ), x.Has2 w → ImportedGeneralCase (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.act2 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.act2 σ) Φ (S.act2 τ x - x) ∈ Ψ.H

def FactorialAutomorphismStability : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def FactorialPeriodModuloFrame : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω]
      [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T (Ψ : S.SpecialisationSubgroupData g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.RationalPoint2 S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → BoundedIntPolynomial g Φ →
      x.Has2 w → ImportedGeneralCase (G g) ξ T w → Polynomial.aeval (S.act2 σ) Φ x ∈ Ψ.H →
        (S.act2 σ ^ (G g).factorial) x - x ∈ Ψ.H

def BoundedIntegerPointCombination : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω]
      [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.RationalPoint2 Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).Has2 (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, AlgOfSize2 g v (b i l)) →
    ∃ o y, S.ω.InChart2 o y ∧ (∑ i, a i • η i).Has2 y ∧ ∀ l, AlgOfSize2 (G g) v (y l)

def AdjoinDegreeAndDiscriminantBound : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), BoundedExceptionalSet g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def BoundedArithmeticDifferenceMultiple : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.BoundedDataWithUniversalPoint g θ → ∀ (Ω : Type) [Field Ω]
      [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) o ξ T (Ψ : S.SpecialisationSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), BoundedExceptionalSet (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.RationalPoint2 S.E) w (n : ℕ), x.Has2 w → ImportedGeneralCase (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.act2 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.act2 τ x - x) ∈ Ψ.H

def PowerActionAnnihilatorStatement : Prop := rationalSubfieldDegreeBound → ∀ G G', IteratedLift 1 G G' → BoundedPowerActionAnnihilator G'
def TorsionReductionAnnihilatorStatement : Prop := rationalSubfieldDegreeBound → FiniteTorsion →
    ClosedSubgroupFiniteIndexModel → integralReductionSubgroups →
  ∀ G G', IteratedLift 1 G G' → BoundedPowerActionAnnihilator G → BoundedTorsionReductionAnnihilator G'
def TorsionCoordinatesStatement : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' →
    QuantitativeInputs G → BoundedGenericLift G G' → BoundedIntegerPointCombination G →
  SpecialisationSizeBound G → BoundedTorsionCoordinates G''
def GroupLawGeneratorBounds : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedGoodReductionSet G'
def PrimeAndFrobeniusLiftStatement : Prop := ∀ G G', IteratedLift 1 G G' → BoundedPrimeAndFrobeniusLift G'
def RelationPolynomialBounds : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
    Size2.IntegralNormalization2 G → BoundedSpecialisation2 G → BoundedSpecializationEquations G'
def SpecializationTransferFromEquations : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
    BoundedSpecializationEquations G → SpecialisationSizeBound G'
def UniformFrameExistenceStatement : Prop := ClosedSubgroupFiniteIndexModel → ∀ G G', IteratedLift 1 G G' →
    QuantitativeInputs G → BoundedDifferentialBasis G → BoundedSubgroupDecomposition G →
  BoundedSpecializationEquations G → BoundedUniformFrameExistence G'
def PolynomialQuotientMapStatement : Prop :=
  ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisation2 G → BoundedDifferenceEquations G →
      BoundedSpecializationEquations G → BoundedPolynomialMapModuloSubgroup G'
def ArithmeticDifferencePolyStatement : Prop := integralReductionSubgroups → localGroupLawEstimate →
    primePowerOrderDescent → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G →
  BoundedTorsionReductionAnnihilator G → BoundedTorsionCoordinates G → BoundedGoodReductionSet G →
      BoundedPrimeAndFrobeniusLift G → SpecialisationSizeBound G → BoundedPolynomialMapModuloSubgroup G →
  BoundedArithmeticDifferencePolynomial G'
def FactorialStabilityStatement : Prop := ∀ G G', IteratedLift 1 G G' → FactorialAutomorphismStability G'
def FramePeriodReduction : Prop := UsesStepsOfStabilizerClosure → InvariantDifferentialDecomposition →
    ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' → QuantitativeInputs G →
  BoundedGenericLift G G' → BoundedRelationsGiveSpecialisation G → SpecialisationSizeBound G →
      BoundedIntegerPointCombination G → FactorialAutomorphismStability G → FactorialPeriodModuloFrame G''
def IntegerPointCombinationStatement : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedIntegerPointCombination G'
def AdjoinDiscriminantStatement : Prop := ∀ G G', IteratedLift 1 G G' → AdjoinDegreeAndDiscriminantBound G'
def DifferenceMultipleFromPeriod : Prop :=
  ∀ G G', IteratedLift 1 G G' → BoundedArithmeticDifferencePolynomial G → FactorialPeriodModuloFrame G →
      BoundedArithmeticDifferenceMultiple G'
def UniformArithmeticBoundsReduction : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' →
    QuantitativeInputs G → BoundedGenericLift G G' →
  BoundedUniversalPoint G → BoundedIntegerPointCombination G → BoundedUniformFrameExistence G →
      BoundedArithmeticDifferenceMultiple G → BoundedDifferentialBasis G → BoundedIntegralApproximation G →
  SpecialisedCoordinateHeightBound G → AdjoinDegreeAndDiscriminantBound G → BoundaryFreeCosetHeightBound G''

end ArithmeticResults.LogCotangent2
