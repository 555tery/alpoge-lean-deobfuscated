/- Reading edition
States minimal model, conductor and radical, Tamagawa index, Tate normal form, and modular
parametrization facts as propositions, with reductions between them and a conductor 11
example.
-/

module
public import P.Consequences.L.LocalReductionTypesAndConductor
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds

@[expose] public section

namespace ArithmeticResults

open StatementData ArithmeticResults.ConductorCount2 Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def MinimalModelExists : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ ImportedIsGloballyMinimal W ∧ importedConductor (W.baseChange ℚ) = importedConductor E

def PositiveConductorAndWeightedRadicalDvd : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    1 ≤ importedConductor (W.baseChange ℚ) ∧ curveWeightedRadical W ∣ importedConductor (W.baseChange ℚ)

def ConductorDivides1728WeightedRadical : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    importedConductor (W.baseChange ℚ) ∣ 1728 * curveWeightedRadical W

def importedNonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def importedLocalIndex {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (importedNonsingularPoints W)).index

noncomputable def importedTamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    importedLocalIndex (W.baseChange ℤ_[p])

def TamagawaDivisorBound : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ importedLocalIndex (W.baseChange ℤ_[p]) ∧
      importedLocalIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    importedTamagawaProduct W ≤ W.Δ.natAbs.divisors.card

def AbcCurveSizeBounds : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    ImportedIsGloballyMinimal W → ∀ N : ℕ, N = importedConductor (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ importedSizeRoot ε K N ^ 12 ∧
      importedFaltingsHeightInt W ≤ log (importedSizeRoot ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (importedTamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * importedSizeRoot ε K N ^ (12 / k : ℝ)

def ConditionalModularFiberBound : Prop :=
  LevelBoundedSignedFrickeModularity → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → AbcInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W → ∀ N : ℕ, N = importedConductor (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), isCompatibleModularCurveData W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ hasScaledLatticePeriods (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        eichlerFiberDegree (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * importedSizeRoot ε K N ^ 2

def TateNormalFormExists : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ∃ (C : VariableChange ℤ_[p]) (κ : KodairaSymbol2), C.u = 1 ∧ IsTateForm2 (C • W.baseChange ℤ_[p]) κ

def AdditiveDiscValuationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), W.Δ ≠ 0 → IsTateForm2 W κ →
    (∀ n, κ ≠ .importedTypeI n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.componentCount2 + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.componentCount2 + 1 + padicValNat p 1728

def NonsingularPointsSubgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (importedNonsingularPoints W) : Set _) = importedNonsingularPoints W

def TamagawaIndexInvariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    importedLocalIndex (C • W) = importedLocalIndex W

def SumLandsInNonsingular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    HasCoefficientOrders2 W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ importedNonsingularPoints W

def AdditiveTamagawaBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), W.Δ ≠ 0 → IsTateForm2 W κ →
    (∀ n, κ ≠ .importedTypeI n) → 1 ≤ importedLocalIndex W ∧ importedLocalIndex W ≤ min 4 κ.componentCount2

def additiveTamagawaReduction : Prop := TamagawaIndexInvariant → SumLandsInNonsingular → AdditiveTamagawaBound

def MultiplicativeTamagawaBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), IsTateForm2 W (.importedTypeI n) →
    1 ≤ importedLocalIndex W ∧ importedLocalIndex W ≤ max n 1

def multiplicativeTamagawaReduction : Prop := TamagawaIndexInvariant → TruncatedXAdditionLaw → MultiplicativeTamagawaBound

def tamagawaDivisorReduction : Prop :=
  TateNormalFormExists → AdditiveDiscValuationBound → TamagawaIndexInvariant → AdditiveTamagawaBound → MultiplicativeTamagawaBound →
    TamagawaDivisorBound

def Conductor11Example : Prop :=
  importedConductor (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    importedTamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end ArithmeticResults
