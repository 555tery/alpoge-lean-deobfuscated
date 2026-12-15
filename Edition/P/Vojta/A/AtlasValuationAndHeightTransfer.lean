/- Reading edition
Defines how valuation conditions on atlas charts yield local Jacobian estimates and
coordinate height bounds, and specifies their roles in transferring arithmetic estimates
to varieties.
-/

import P.Arithmetic.P.PairToAtlasTransferStatements
import P.Vojta.P.ParameterizedAtlasPlaceBounds
import P.Vojta.G.GermSizeAndExtensionStatements
import P.Vojta.E.ExplicitAtlasSmallPointTower
import P.Vojta.E.EffectiveTangentAndRadicalBoundTargets

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module Height ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2
open StatementData (expTower)
open Fintype (card)

def transferCost (N : ℕ+) (S : ℕ) : ℕ+ := (N * factorialPNat (2 ^ S)) ^ S

section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)

def dualDerivation2 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j

def coordinateDerivativeSet (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = iterDeriv (dualDerivation2 D (t ∘ I)) L h}

def HasValuationLogJacobianCover (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, ContainsCoords O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * logJacobianDet D u)
end

def Germ.HasLocalLogJacobianWitness {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : IndexSet F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ logJacobianDet 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (logJacobianDet 𝒢.D u))) - nonUnitLogNorm w (𝒢.z.val ∘ u) + Real.log (w.bound N)

def GermLogJacobianPlaceSumBound (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.Admissible4 a 2 L 3 → 2 ^ (L + endpointCutWeight a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.weightedSimplex 2 L u) → Exceptional2 (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : IndexSet F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.HasLocalLogJacobianWitness Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)

def SizedMembershipOfGenerators : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.Admissible4 a X L 3 → (∀ l, 𝒢.weightedSimplex X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, Sized2 X L 𝒢.T f → 𝒢.weightedSimplex X L f

def BoundedAlgebraicElementCount : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | AlgOfSize2 g T f}.Finite ∧ {f | AlgOfSize2 g T f}.ncard ≤ size (endpointCutWeight g 2)

def CoordinateDerivativeSetBounds : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.Admissible4 a X L 4 → s ≤ a → (∀ j, 𝒢.weightedSimplex X L (t j)) → 𝒢.weightedSimplex X L h → (coordinateDerivativeSet 𝒢.D t h).Finite ∧
    (coordinateDerivativeSet 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ coordinateDerivativeSet 𝒢.D t h, 𝒢.weightedSimplex X (L + endpointCutWeight a 4) u

def ValuationToNormLowerBound : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.Admissible4 a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.weightedSimplex 2 L (y i)) → (∀ j, 𝒢.weightedSimplex 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, ContainsCoords O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : IndexSet F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (transferCost N (size (L + endpointCutWeight a 4))) * w.norm (𝒢.z.val (b j))

def ValuationCoverPlaceTransfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.Admissible4 a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.weightedSimplex 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, ContainsCoords O (t i)) →
    ∀ w : IndexSet F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (transferCost 1 (size (L + endpointCutWeight a 5)))

def LogJacobianWitnessTransfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : IndexSet F) (N : ℕ+), 𝒢.Admissible4 a 2 L 3 → (∀ j, 𝒢.weightedSimplex 2 L (t j)) → 𝒢.weightedSimplex 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * transferCost N (size (L + endpointCutWeight a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.weightedSimplex 2 L u) → HasValuationLogJacobianCover 𝒢.D Φ t b →
      𝒢.HasLocalLogJacobianWitness Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.logNorm2)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, ContainsCoords O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * jacobianDet4 𝒢.D (t ∘ I))) →
      𝒢.HasLocalLogJacobianWitness (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))

def ParameterHeightFromSections : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.Admissible4 a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.weightedSimplex 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.weightedSimplex 2 L (f i)) → (∀ l, 𝒢.weightedSimplex 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), ContainsCoords O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : IndexSet F → Fin q) (N : ℕ+),
    (∀ (w : IndexSet F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + endpointCutWeight a 3) * ((∑ᶠ w : IndexSet F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (transferCost N (size (L + endpointCutWeight a 5)) : ℕ)))

def VarietyPointLocalRealization : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (F : Type) [Field F] [Algebra k F]
  (P : V.RationalPoint2 F), ∃ z : ArithmeticCore.V.RationalPoint2 V.K F, z.val = P.value2 ∧ (∀ f, f ∈ z.A ↔ IsRegularAt2 P.pt f) ∧ Main7.InvMemOfValNeZero z ∧
    Subfield.closure (z.A : Set V.K) = ⊤

def AtlasValuationProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s)
  (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, ContainsCoords O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.Divisor2) (φ κ : V.K), K.IsDivisorOf2 (φ • wedge2 𝒜.τ) → K.IsEquationOn2 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, ContainsCoords O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * jacobianDet4 shiftDerivation (𝒜.t i ∘ I))) ∧
      ∀ (D : V.Divisor2) (h : V.K), D.IsNormalCrossings2 → D.IsEquationOn2 (𝒜.U i) h →
        HasValuationLogJacobianCover shiftDerivation (coordinateDerivativeSet shiftDerivation (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.Divisor2) (m : ℕ) (f σ : V.K), A.IsEquationOn2 (𝒜.U i) f → A.PoleOrderAtMost m σ →
      ∀ O : ValuationSubring V.K, ContainsCoords O (𝒜.t i) → σ * f ^ m ∈ O

def logSizeBudget (g j : ℕ) : ℕ := 2 ^ endpointCutWeight g 5 + (Nat.log 2 (j + 1) + 1)

def AtlasFrameEstimateTransfer : Prop := ∀ e err, TangentMinorEstimate e err →
  ParameterizedAtlasPlaceBound (fun g j d => e g (logSizeBudget g j) d + expTower 3 (endpointCutWeight g 3))
    fun g j d L => err g (logSizeBudget g j) d L + (d * expTower 4 (endpointCutWeight g 4) : ℕ)

def GermJacobianPlaceSumAssembly : Prop := ProductFormulaProperties → GermBasicProperties → PerturbationStabilityStatement → HasTranscendenceBound → ∀ e err, TangentMinorEstimate e err → GermLogJacobianPlaceSumBound e err
def SizedMembershipAssembly : Prop := GermBasicProperties → HasTranscendenceBound → SizedMembershipOfGenerators
def CoordinateDerivativeSetAssembly : Prop := GermBasicProperties → PerturbationStabilityStatement → CoordinateDerivativeSetBounds
def ValuationTransferReduction : Prop := ProductFormulaProperties → GermBasicProperties → IntegralRelationBound → ValuationToNormLowerBound
def ValuationCoverTransferAssembly : Prop := ProductFormulaProperties → GermBasicProperties → ValuationToNormLowerBound → ValuationCoverPlaceTransfer
def LogJacobianWitnessAssembly : Prop := ProductFormulaProperties → GermBasicProperties → PerturbationStabilityStatement → ValuationToNormLowerBound → LogJacobianWitnessTransfer
def ParameterHeightAssembly : Prop := ProductFormulaProperties → GrowthIterationProperties → PolynomialBoundProperties → holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound → GermBasicProperties → HasTranscendenceBound →
  ValuationToNormLowerBound → ParameterHeightFromSections
def AtlasValuationAssembly : Prop := ValuativeCenterExists → KaehlerRankEqDim → DetPairingExists → AffineCanonicalFormIntegral → AffineNormalCrossingFrame →
  AtlasValuationProperties
def AtlasFrameTransferAssembly : Prop := ProductFormulaProperties → DualBasisAndAlgebraicRelations → GermBasicProperties → VarietyPointLocalRealization → AtlasValuationProperties → SizedMembershipOfGenerators → BoundedAlgebraicElementCount →
  CoordinateDerivativeSetBounds → ValuationCoverPlaceTransfer → LogJacobianWitnessTransfer → ParameterHeightFromSections → (∀ e err, TangentMinorEstimate e err → GermLogJacobianPlaceSumBound e err) →
  AtlasFrameEstimateTransfer
def SmallPointBoundAssembly : Prop := ProductFormulaProperties → DualBasisAndAlgebraicRelations → VarietyPointLocalRealization → AtlasValuationProperties → ValuationCoverPlaceTransfer → AtlasCoordinateBound atlasSmallPointTowerBound
def FrameAndPositivityAssembly : Prop := AtlasFrameEstimateTransfer → ExplicitTangentMinorEstimate → AtlasCoordinateBound atlasSmallPointTowerBound → ExplicitAtlasPlaceBound ∧ positivity_explicit2
def ExceptionalSplitStatement : Prop := GermBasicProperties → GermEmbeddingBase → GermPointExtension → HasTranscendenceBound → ExplicitTangentMinorEstimate →
  Main7.DegreeBoundStatement arithmeticTowerBound arithmeticTowerBound
def UnitEquationHeightStatement : Prop := PolynomialBoundProperties → ExplicitTangentMinorEstimate → Main7.EffectiveHeightBound arithmeticTowerBound arithmeticTowerBound

end ArithmeticCore.V.AtlasAssembly
