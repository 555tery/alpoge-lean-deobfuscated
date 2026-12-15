/- Reading edition
Collects the propositional statements used in the log-cotangent argument, covering
reduction subgroups, local group law estimates, Frobenius-like places, torsion
annihilators, Galois-stable torsion covers, and their implication chains toward coset
finiteness.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.T.TorusExtensionsAndGroupLawStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial

def UniformIntegralGroupLaws : Prop :=
  ∀ S : ProductCompatibility, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.IntegralGroupLaw O

def integralReductionSubgroups : Prop :=
  ∀ (S : ProductCompatibility) (O : ValuationSubring S.E), S.IntegralGroupLaw O → ∃ H H₁ : AddSubgroup (S.G.RationalPoint2 S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.reducesTo2 O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.reducesTo2 O p q

def localGroupLawEstimate : Prop :=
  ∀ (S : ProductCompatibility) (O : ValuationSubring S.E), S.IntegralGroupLaw O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.InChart2 o e → (0 : S.G.RationalPoint2 S.E).Has2 e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.RationalPoint2 S.E) x y (γ γ' : O.ValueGroup), p.Has2 x → q.Has2 y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).Has2 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.RationalPoint2 S.E) (m : ℕ), S.reducesTo2 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def frobeniusPlaceExists : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ isFrobeniusLift O q σ) ∧
          finiteValueGroupSegment O p {τ | τ ∈ F.fixingSubgroup ∧ isFrobeniusLift O 1 τ}

structure ProjectiveGroupCoords {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  exists_point_of_equations : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  hasCoords_iff_importedCoordinates : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def rationalSubfieldDegreeBound : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def torsionFrobeniusAnnihilator (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : ProjectiveGroupCoords law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      isDivisibleSubgroup (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def nonzeroAnnihilatorOfDegreeBound : Prop := rationalSubfieldDegreeBound → torsionFrobeniusAnnihilator (· ≠ 0)

def coprimeAnnihilatorUpgrade : Prop := torsionFrobeniusAnnihilator (· ≠ 0) → torsionFrobeniusAnnihilator coprimeToCyclotomic

def torsionReductionAnnihilator : Prop :=
  ∀ (S : ProductCompatibility) (O : ValuationSubring S.E), S.IntegralGroupLaw O → (∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → isFrobeniusLift O q σ → ∃ F : Polynomial ℤ, coprimeToCyclotomic F ∧
      ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.reducesTo2 O (Polynomial.aeval (S.act2 σ) F u) 0

def ReductionPolynomialActionStatement : Prop :=
  FiniteTorsion → ClosedSubgroupFiniteIndexModel → integralReductionSubgroups → torsionFrobeniusAnnihilator coprimeToCyclotomic → torsionReductionAnnihilator

def ReductionTorsionBoundModuloStabilizer : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.IntegralGroupLaw O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ isFrobeniusLift O 1 τ) → finiteValueGroupSegment O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.RationalPoint2 S.E, IsOfFinAddOrder u → S.reducesTo2 O u 0 →
          (∀ τ ∈ I, S.act2 τ u - u ∈ S.specialisationStabilizer P) → c • u ∈ S.specialisationStabilizer P

def ReductionTorsionBoundReduction : Prop :=
  ClosedSubgroupFiniteIndexModel → StabilizerClosureAndAvoidance → PolynomialMapModuloStabilizer → integralReductionSubgroups → localGroupLawEstimate → ReductionTorsionBoundModuloStabilizer

def primePowerOrderDescent : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def galoisStableTorsionCover : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.G.integralDivision → S.Generates2 P → ∀ Γ₀ : AddSubgroup (S.G.RationalPoint2 S.E), Γ₀.FG →
    S.zariskiDominated {p ∈ S.specialisations P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.RationalPoint2 S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.isDenseSpecialisationSet P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ coprimeToCyclotomic Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.act2 τ γ = γ) ∧ ∀ t ∈ A, S.act2 τ t ∈ A ∧
          Polynomial.aeval (S.act2 σ) Φ (S.act2 τ t - t) ∈ S.specialisationStabilizer P

def kernelFrobeniusAssembly : Prop :=
  FiniteTorsion → ClosedSubgroupFiniteIndexModel → StabilizerClosureAndAvoidance → FiniteFieldOfDefinitionForLocus → FinitelyGeneratedFieldOfDefinition → UniformIntegralGroupLaws → integralReductionSubgroups →
    localGroupLawEstimate → frobeniusPlaceExists → torsionReductionAnnihilator → ReductionTorsionBoundModuloStabilizer → primePowerOrderDescent → galoisStableTorsionCover

def torsionCosetsDifferInStabilizer : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.G.integralDivision → S.Generates2 P → ∀ Γ₀ : AddSubgroup (S.G.RationalPoint2 S.E), Γ₀.FG →
    S.zariskiDominated {p ∈ S.specialisations P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.specialisations P, ∀ c' ∈ S.specialisations P, c - c' ∈ S.specialisationStabilizer P

def torsionCosetAssembly : Prop :=
  ClosedSubgroupFiniteIndexModel → StabilizerClosureAndAvoidance → FiniteFieldOfDefinitionForLocus → DifferencesInStabilizerOfSteps → UniformIntegralGroupLaws → integralReductionSubgroups → galoisStableTorsionCover →
    ArithmeticPeriodModuloStabilizer → (∀ R, R ≠ 0 → SelfStepsOfIntegralMultiples R) → torsionCosetsDifferInStabilizer

def FiniteCosetsFromDivisionStatement : Prop := torsionCosetsDifferInStabilizer → finiteCosetIntersection

def projModelIntegralDivision : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : ProjectiveGroupFunctor ρ, (∀ j, T.degreeBound30 j) → ∀ (t : ℕ) (X : TorusExtension T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), Homogeneous2 ρ' → ∀ (T' : ProjectiveGroupFunctor ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.CoordinateFamily R ≃+ T'.CoordinateFamily R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.CoordinateFamily R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : importedLogForms ρ') (G : ω.importedGroupLaw), (∀ b, ω.Λ b = ∅ ↔ T'.degreeBound30 b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.CoordinateFamily L ≃+ G.RationalPoint2 L, ∀ P x, (e P).Has2 x ↔ T'.Has2 P x) →
      G.integralDivision

end ArithmeticResults.LogCotangent2
