/- Reading edition
Formulates relations among specialization loci, stabilizers, differential constraints,
ultraproducts and arithmetic actions, including reductions for integral multiples of
points.
-/

module
public import P.Consequences.P.ProductCompatibilitySetup

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial

def FiniteTorsion : Prop := ∀ (S : ProductCompatibility) (m : ℕ), m ≠ 0 → {p : S.G.RationalPoint2 S.E | m • p = 0}.Finite

def ClosedSubgroupFiniteIndexModel : Prop :=
  ∀ (S : ProductCompatibility) (H : AddSubgroup (S.G.RationalPoint2 S.E)), (∀ p : S.G.RationalPoint2 S.E,
      S.zariskiDominated H p → p ∈ H) →
    ∃ H₀, S.isGenericDivisibleSubgroup H₀ H

def StabilizerClosureAndAvoidance : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → (∀ p : S.G.RationalPoint2 S.E, S.zariskiDominated (S.specialisationStabilizer P) p →
        p ∈ S.specialisationStabilizer P) ∧
      ∀ (A : Set (S.G.RationalPoint2 S.E)) (U : Finset (S.G.RationalPoint2 S.E)), S.isDenseSpecialisationSet P A →
          (∀ u ∈ U, u ∉ S.specialisationStabilizer P) →
        S.isDenseSpecialisationSet P {p ∈ A | ∀ u ∈ U, p + u ∉ S.specialisations P}

def DifferencesInStabilizerOfSteps : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.RationalPoint2 K)
    (δ : S.G.RationalPoint2 L), S.Generates2 P → S.UsesStepsOf P δ → ∀ c ∈ S.specialisations δ,
        ∀ c' ∈ S.specialisations δ, c - c' ∈ S.specialisationStabilizer P

def UsesStepsOfStabilizerClosure : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.RationalPoint2 K)
    (δ : S.G.RationalPoint2 L), S.Generates2 P → S.zariskiDominated (S.specialisationStabilizer P) δ → S.UsesStepsOf P δ

def FiniteFieldOfDefinitionForLocus : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.specialisations P ↔ S.act2 τ p ∈ S.specialisations P) ∧
      ∀ A A' : Set (S.G.RationalPoint2 S.E), S.zariskiDominated A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.act2 τ p ∈ A') →
        S.zariskiDominated A' P

def PolynomialMapModuloStabilizer : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → ∀ S₀ G₀, S.isGenericDivisibleSubgroup S₀ (S.specialisationStabilizer P) → S.isGenericDivisibleSubgroup G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.InChart2 o e → (0 : S.G.RationalPoint2 S.E).Has2 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.Has2 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.RationalPoint2 S.E, p'.Has2 (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).Has2 y → y o = 1 → eval y (f o) ≠ 0 → p'.Has2 fun l => eval y (f l)

def PointRelationConstruction : Prop := StableDerivationsAndConstants → FormCombinationDescent →
    IntegralDifferentialLift → DifferencesInStabilizerOfSteps → UsesStepsOfStabilizerClosure →
    PolynomialMapModuloStabilizer

def InvariantDifferentialDecomposition : Prop :=
  ∀ (S : ProductCompatibility) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.RationalPoint2 L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.logDerivative D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def EquivariantPointUltraproduct : Prop :=
  ∀ (S : ProductCompatibility) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.RationalPoint2 S.E) →+ S.G.RationalPoint2 L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.RationalPoint2 S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).Has2 (x i)) →
      (γ t).Has2 fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.specialisations (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.act2 σ (t i)

def UniformMatrixPowerStability : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def ArithmeticPeriodModuloStabilizer : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.isDenseSpecialisationSet P A → (∀ t ∈ A, Polynomial.aeval (S.act2 σ) Φ t ∈
          S.specialisationStabilizer P) →
        ∃ (j : ℕ) (c : S.G.RationalPoint2 S.E), j ≠ 0 ∧ S.isDenseSpecialisationSet P {t ∈ A | (S.act2 σ ^ j) t -
            t - c ∈ S.specialisationStabilizer P}

def ArithmeticPeriodReduction : Prop :=
  FiniteFieldOfDefinitionForLocus → DifferencesInStabilizerOfSteps → UsesStepsOfStabilizerClosure →
      InvariantDifferentialDecomposition → EquivariantPointUltraproduct → UniformMatrixPowerStability →
      ArithmeticPeriodModuloStabilizer

def SelfStepsOfIntegralMultiples (R : ℕ) : Prop :=
  ∀ (S : ProductCompatibility) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K),
    S.Generates2 P → ∀ S₀ ≤ S.specialisationStabilizer P, isDivisibleSubgroup S₀ → ∀ F : IntermediateField S.k S.E,
        FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.RationalPoint2 S.E)), S.isDenseSpecialisationSet P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.act2 τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.UsesStepsOf P P

def IntegralSelfStepsReduction : Prop :=
  StableDerivationsAndConstants → IntegralDifferentialDescent → ValuationCoverSpecialisation →
      SimultaneousNonintegrality2 → FiniteFieldOfDefinitionForLocus → SelfStepsOfIntegralMultiples 1

def SelfStepsFromUnitMultiplier : Prop := SelfStepsOfIntegralMultiples 1 → ∀ R, R ≠ 0 → SelfStepsOfIntegralMultiples R

end ArithmeticResults.LogCotangent2
