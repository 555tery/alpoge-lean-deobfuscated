/- Reading edition
Defines quantitative hypotheses and reductions linking generic lifts, specialization,
differential constraints, integral representatives and height estimates to a bounded coset
list.
-/

module
public import P.Consequences.E.EffectiveSubgroupAndCosetBounds
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Vojta.E.EffectiveSpecializationHeightReductions
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

def QuantitativeInputs (G : ℕ → ℕ) : Prop :=
  Size2.BoxEstimates G ∧ Field.JacobianStatement ∧ Field.finiteFamilyBounds G ∧ Field.LabelHeightStatement G ∧ Field.finiteSetHeightStatement G ∧
    QuotientHeightBound G ∧ Lang2.ImplicitDerivativeHeightBound G ∧ Lang2.PolynomialSectionHeightBound G ∧ ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound G

namespace ProductCompatibility
variable (S : ProductCompatibility)

def DataAndLawsOfSize (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, DataOfSize2 g θ S.ρ S.ω ∧ S.G.LawsOfSize2 g θ

def PointOfSize (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.RationalPoint2 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.InChart2 o b ∧ δ.Has2 b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, AlgOfSize2 g (fun t : T => b t) (b l)

structure DifferentialBasisData (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  inChart : S.ω.InChart2 o ξ
  has_transfer : P.Has2 ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, AlgOfSize2 g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, QuotOfSize2 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  lamSpec : ∀ i b, Exceptional2 g (fun _ : Unit => lam i b) ∧
    QuotOfSize2 g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, PreservesFormImage (fun D : Derivation S.E Ω Ω => S.logDerivative D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.logDerivative D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.logDerivative D P = fun b => algebraMap S.E Ω (v b)

end ProductCompatibility

variable (G G' : ℕ → ℕ)

def BoundedGenericLift : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ SpecializesPolynomialRelations E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, AlgOfSize2 m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def AlgebraicRootSizeBound : Prop :=
  ∀ (E : IndependentParameterField) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, AlgOfSize2 g E.y (R.coeff i)) → R.eval x = 0 → AlgOfSize2 (G g) E.y x

def BoundedSpecialisation2 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, AlgOfSize2 g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, AlgOfSize2 (G g') u (w' l)) ∧
        SpecializesPolynomialRelations C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def BoundedUniversalPoint : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsGenericPoint2 o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (zetaZero : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PointOfSize (G g) Z chartIndex4 zetaZero T₀ ∧ S.specialisations Z = Set.univ

def BoundedDifferentialBasis : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.PointOfSize g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.DifferentialBasisData (G g) θ P o ξ C)

def BoundedSubgroupDecomposition : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.DifferentialBasisData g θ P o ξ C),
    ∃ (Q : S.G.RationalPoint2 C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.RationalPoint2 S.E)) (δ : S.G.RationalPoint2 Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.InChart2 o η ∧ Q.Has2 η ∧ (∀ l, AlgOfSize2 (G g) Γ.u (η l)) ∧ SpecializesPolynomialRelations C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.specialisations δ = H ∧ H ≤ S.specialisationStabilizer P ∧
      S.PointOfSize (G g) δ o' b T

def BoundedDifferenceEquations : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PointOfSize g Z chartIndex4 ζ T₀ → S.specialisations Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.RationalPoint2 L) o b T,
    S.PointOfSize g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.RationalPoint2 K₁),
      (∀ l, UnivariateCoefficientBound (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.RationalPoint2 M) x,
        X.Has2 x → x chartIndex4 = 1 →
        (∀ (η : S.G.RationalPoint2 M) y, κ.Specialises2 S.E η → δ.Specialises2 S.E (X - η) → η.Has2 y → y chartIndex4 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.RationalPoint2 M) (y : Fin (S.r + 1) → M),
          κ.Specialises2 S.E η ∧ δ.Specialises2 S.E (X - η) ∧ η.Has2 y ∧ y chartIndex4 = 1)

def BoundedAvoidingTranslates : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PointOfSize g Z chartIndex4 ζ T₀ → S.specialisations Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.RationalPoint2 S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).Has2 (y j) ∧ ∀ l, Exceptional2 (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.RationalPoint2 M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.act2 τ (s j))).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0

def BoundedIntegralApproximation : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PointOfSize g Z chartIndex4 ζ T₀ → S.specialisations Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.DifferentialBasisData g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.InChart2 (o' j) (y j) ∧ (∀ l, AlgOfSize2 (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value2 b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.logDerivative D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → HasIntegralChartWithEmptyBoundary S.ω.Λ O ξ →
        ∃ j, HasIntegralChartWithEmptyBoundary S.ω.Λ O fun l => algebraMap C Ω (y j l)

def IntegralAtFinitePlace {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def ValuativeChartBound : Prop :=
  ∀ (E : IndependentParameterField) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.StructuralData g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → HasIntegralChartWithEmptyBoundary Λ O (fun l => ξ (none, l)) →
      ∃ j, HasIntegralChartWithEmptyBoundary Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), Bounded2 (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), Specialises2 ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → IntegralAtFinitePlace Λ w (fun l => x (none, l)) →
          ∃ j, IntegralAtFinitePlace Λ w fun l => x (some j, l)

def SpecialisedCoordinateHeightBound : Prop :=
  ∀ (S : ProductCompatibility) (g : ℕ) (θ : S.k), S.DataAndLawsOfSize g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, AlgOfSize2 g u (y i)) →
    (∀ i, Exceptional2 g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, PreservesFormImage w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, Bounded2 (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises2 W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def GenericLiftReduction : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedGenericLift G G'
def AlgebraicRootSizeReduction : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → AlgebraicRootSizeBound G'
def BoundedSpecialisation : Prop := ∀ G G', IteratedLift 1 G G' → BoundedSpecialisation2 G'
def UniversalPointReduction : Prop := ClosedSubgroupFiniteIndexModel → ∀ G G', Good G → BoundedGenericLift G G' → BoundedUniversalPoint G'
def DifferentialBasisReduction : Prop := StableDerivationsAndConstants → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedDifferentialBasis G'
def SubgroupDecompositionReduction : Prop :=
  DifferencesInStabilizerOfSteps → UsesStepsOfStabilizerClosure → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisation2 G → BoundedSubgroupDecomposition G'
def DifferenceEquationsReduction : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisation2 G → BoundedDifferenceEquations G'
def BoundedTranslatesFromSpecialisation : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → BoundedSpecialisation2 G → BoundedAvoidingTranslates G'
def IntegralApproximationReduction : Prop := UsesStepsOfStabilizerClosure → IntegralDifferenceTransfer → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → AlgebraicRootSizeBound G → BoundedSubgroupDecomposition G →
  BoundedDifferenceEquations G → BoundedAvoidingTranslates G → BoundedIntegralApproximation G'
def FinitePlaceTransferReduction : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → ValuativeChartBound G'
def CoordinateHeightReduction : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → SpecialisedCoordinateHeightBound G'
def CosetListReduction : Prop := ∀ G G' G'', IteratedLift 1 G G' → IteratedLift 1 G' G'' → QuantitativeInputs G → BoundedGenericLift G G' →
  BoundedUniversalPoint G → BoundedDifferentialBasis G → BoundedSubgroupDecomposition G → BoundedIntegralApproximation G → ValuativeChartBound G → SpecialisedCoordinateHeightBound G →
  importedCosetListWith G'' (growthValue G'')

end ArithmeticResults.LogCotangent2
