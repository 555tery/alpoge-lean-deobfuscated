/- Reading edition
Defines polynomial specialization and formulates reductions linking integral points,
differential relations, valuation subrings and arithmetic obstructions to simultaneous
integrality.
-/

module
public import P.Consequences.D.DenseSubgroupsAndLogFormCriteria
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial

def HasIntegralChartWithEmptyBoundary {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (O : ValuationSubring L)
    (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def SpecializesPolynomialRelations (E : Type) {K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L] (ξ : n → K)
    (x : n → L) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0

def IntegralDifferenceTransfer : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
    (∀ t ∈ T, algebraMap k L t ∈ O) → ∃ H : AddSubgroup (G.RationalPoint2 L), ∀ P x, P.Has2 x → (P ∈ H ↔ HasIntegralChartWithEmptyBoundary ω.Λ O x)

def ValuationControlledExtension : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S],
    Function.Injective (algebraMap R S) → ∃ f : R, f ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : R →+* L),
      φ f ≠ 0 → ∃ ψ : S →+* L, ψ.comp (algebraMap R S) = φ ∧
        ∀ O : ValuationSubring L, (∀ x, φ x ∈ O) → (φ f)⁻¹ ∈ O → ∀ y, ψ y ∈ O

def IntegralDifferentialLift : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 →
  ∀ (E K K₀ : Type) [Field E] [IsAlgClosed E] [Field K] [Field K₀] [Algebra k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    (m p : ℕ) (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E),
    (∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e)) →
    ∀ (o : Fin (r + 1)) (β : Fin (r + 1) → K), ω.InChart2 o β →
    (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value2 a o β D = 0) →
    (∀ j, ∃ D : Derivation E K K, ∀ a, ω.value2 a o β D = algebraMap E K (e j a)) →
    ∀ (chartIndex4 : Fin (r + 1)) (ζ : Fin (r + 1) → K₀), ω.InChart2 chartIndex4 ζ → IntermediateField.adjoin E (Set.range ζ) = ⊤ →
    ∃ q : MvPolynomial (Fin (r + 1)) E, aeval ζ q ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
        (x : Fin (r + 1) → L), SpecializesPolynomialRelations E ζ x → aeval x q ≠ 0 →
        ∃ (o' : Fin (r + 1)) (η : Fin (r + 1) → L), ω.InChart2 o' η ∧
          (∀ O : ValuationSubring L, (∀ c, algebraMap E L c ∈ O) → (∀ l, x l ∈ O) → (aeval x q)⁻¹ ∈ O →
            ∀ l, η l ∈ O) ∧
          ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.value2 a o' η D = ∑ a, lam i a • ω.value2 a chartIndex4 x D) ∧
            ((∀ i, ∑ a, lam i a • ω.value2 a chartIndex4 x D = 0) → ∀ l, D (η l) = 0)

def DifferentialRelationSpecialisation : Prop := ValuationControlledExtension → IntegralDifferentialLift

def GenericPointTranslateCover : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (hρ : Homogeneous2 ρ)
    (ω : importedLogForms ρ) (G : ω.importedGroupLaw)
    (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.RationalPoint2 K), ω.InChart2 o ξ → P.Has2 ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra E K₀) (_ : Algebra k K₀) (_ : IsScalarTower k E K₀) (chartIndex4 : Fin (r + 1))
      (ζ : Fin (r + 1) → K₀), ω.InChart2 chartIndex4 ζ ∧ IntermediateField.adjoin E (Set.range ζ) = ⊤ ∧
      ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ζ q ≠ 0 → ∃ (N : ℕ) (s : Fin N → G.RationalPoint2 E)
        (x : Fin N → Fin (r + 1) → K),
        (∀ j, (P - G.map hρ (IsScalarTower.toAlgHom k E K) (s j)).Has2 (x j) ∧ SpecializesPolynomialRelations E ζ (x j) ∧
          aeval (x j) q ≠ 0) ∧
        ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → HasIntegralChartWithEmptyBoundary ω.Λ O ξ →
          ∃ j, (∀ l, x j l ∈ O) ∧ (aeval (x j) q)⁻¹ ∈ O

def IntegralDifferentialDescent : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 →
  ∀ (E C K : Type) [Field E] [IsAlgClosed E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K]
    [Algebra E C] [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (m p : ℕ) (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E),
    (∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e)) →
    (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a o ξ v = 0) →
    (∀ j, ∃ v : Derivation C K K, ∀ a, ω.value2 a o ξ v = algebraMap E K (e j a)) →
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (r + 1)) (y : Fin N → Fin (r + 1) → C),
      (∀ j, 0 < n j ∧ ω.InChart2 (o' j) (y j) ∧
        ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
          ∀ i, algebraMap C K (∑ a, lam i a • ω.value2 a (o' j) (y j) D') = n j • ∑ a, lam i a • ω.value2 a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → HasIntegralChartWithEmptyBoundary ω.Λ O ξ →
        ∃ j, HasIntegralChartWithEmptyBoundary ω.Λ O fun l => algebraMap C K (y j l)

def DifferentialDescentStatement : Prop := FormCombinationDescent → IntegralDifferenceTransfer → IntegralDifferentialLift → GenericPointTranslateCover → IntegralDifferentialDescent

def ValuationCoverSpecialisation : Prop :=
  ∀ (r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (E K : Type) [Field E] [Field K] [Algebra E K]
    (ξ : Option (Fin N) × Fin (r + 1) → K),
    (∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → HasIntegralChartWithEmptyBoundary Λ O (fun l => ξ (none, l)) →
      ∃ j, HasIntegralChartWithEmptyBoundary Λ O fun l => ξ (some j, l)) →
    ∃ T : Finset E, ∀ x : Option (Fin N) × Fin (r + 1) → E, SpecializesPolynomialRelations E ξ x → (∀ i, ξ i ≠ 0 → x i ≠ 0) →
      ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) → HasIntegralChartWithEmptyBoundary Λ O (fun l => x (none, l)) →
        ∃ j, HasIntegralChartWithEmptyBoundary Λ O fun l => x (some j, l)

def LinearArithmeticGrowthBound : Prop := ∀ d, ArithmeticCore.V.LogJacobianHeightBound3 {d} fun C L => C * (1 + L)

def LogJacobianPlaceObstruction : Prop :=
  ∀ (P : StatementData.Pair) (f : Fin (P.n + 1) → P.K), 0 < P.n → AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (U : Finset P.K) (R : ℕ), 0 < R → ∀ (F : Type) [Field F] [NumberField F], ∃ 𝒢 : Finset P.K,
    ∀ z : ArithmeticCore.V.RationalPoint2 P.K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) →
      (∀ v : InfinitePlace F, ∃ u : Fin P.n → P.K, (∀ t, u t ∈ U) ∧
        ∀ i, v (z.val (f i)) ≤ R * v (z.val (P.logJacobian2 u))) →
      ¬ ∀ w : FinitePlace F, ∃ u : Fin P.n → P.K, (∀ t, u t ∈ U) ∧
        (∀ i, w (R * z.val (f i)) ≤ w (z.val (P.logJacobian2 u))) ∧ (w R = 1 → ∀ t, w (z.val (u t)) = 1)

def LogJacobianHeightBound2 : Prop := LinearArithmeticGrowthBound → LogJacobianPlaceObstruction

def SimultaneousNonintegrality2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C]
    [Algebra k C] [IsScalarTower k E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (r + 1))
    (y : Fin N × Fin (r + 1) → C) (lam : Fin p → Fin ω.g → E) (w : Derivation E C C → Fin p → C),
    (∀ j, 0 < n j ∧ ω.InChart2 (o j) (fun l => y (j, l)) ∧
      ∀ (D : Derivation E C C) i, ∑ a, lam i a • ω.value2 a (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, PreservesFormImage w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ∀ T : Finset E,
      ∃ q : MvPolynomial (Fin N × Fin (r + 1)) E, aeval y q ≠ 0 ∧
        ∀ z : Fin N × Fin (r + 1) → E, (∀ i, z i ∈ F) → SpecializesPolynomialRelations E y z → aeval z q ≠ 0 →
          ∃ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) ∧ ∀ j, ¬ HasIntegralChartWithEmptyBoundary ω.Λ O fun l => z (j, l)

def SimultaneousNonintegrality : Prop := LogJacobianPlaceObstruction → SimultaneousNonintegrality2

def IntegralPointReductionStatement : Prop :=
  StableDerivationsAndConstants → IntegralDifferentialDescent → ValuationCoverSpecialisation → IntegralDifferenceTransfer → FinitelyGeneratedFieldOfDefinition → SimultaneousNonintegrality2 →
    DenseSubgroupLogFormCriterion fun _ => True

end ArithmeticResults.LogCotangent2
