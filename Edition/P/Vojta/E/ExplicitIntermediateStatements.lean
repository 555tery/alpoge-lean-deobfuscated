/- Reading edition
Defines the intermediate propositions of the argument, including pivot normalization,
determinant bounds via absolute values, derivation size facts, local volume facts, bracket
basis existence and rational height bounds from local combinations.
-/

module
public import P.Vojta.S.SpecializationAndVolumeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)
open Fintype (card)
variable (G : ℕ → ℕ)

def PivotNormalization2 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < determinantValue w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ archimedeanFactor2 w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ determinantValue w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ determinantValue w A * (w P.det * w R.det)

def LinearCombinationDetBound : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < determinantValue w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * determinantValue w (fun α => A α ∘ .inl) ≤
      archimedeanFactor2 w (G (card ι + card κ + card μ + card τ)) * determinantValue w A

def BilinearFormDetBound : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < determinantValue w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * determinantValue w (fun α => A α ∘ .inl) ^ 2 ≤
      archimedeanFactor2 w (G (card ι + card κ + card μ + card τ)) * determinantValue w A ^ 2

def VolumeBaseChangeBound : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < determinantValue w A → 0 < determinantValue w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    determinantValue w A * determinantValue w (fun α => A' α ∘ .inl) ≤
      archimedeanFactor2 w (G (card ι + card ι' + card κ + card κ' + card μ)) * (determinantValue w A' * determinantValue w fun α => A α ∘ .inl)

def LimitInequalityTransfer : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ placeNorm w y * a w ≤ archimedeanFactor2 (stageFactor w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def BoundedDerivationFacts : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.Size2 g →
  X.IndependentVerticalDerivations g v → card κ ≤ X.s ∧ (∀ a f, AlgOfSize2 g X.y f → AlgOfSize2 (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, AlgOfSize2 g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, AlgOfSize2 (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, AlgOfSize2 g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.IndependentVerticalDerivations (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def LocalVolumeFacts : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v →
    (∀ w, 0 < X.localVolume E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) ∧ logJacobianDet v f ≠ 0 ∧
        X.localVolume E Φ v w = placeNorm w (X.z.val (logJacobianDet v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) → placeNorm w (X.z.val (logJacobianDet v f)) ≤ X.localVolume E Φ v w) ∧
    (Function.support fun w => Real.log (X.localVolume E Φ v w)).Finite ∧ |X.volume3 E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.IndependentVerticalDerivations g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.volume3 E Φ v' = X.volume3 E Φ v

def DerivationExtensionCompatible {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def DerivationFrameExtension : Prop := ∀ (X X' : GaussianRayAgreement) (ε : GaussianRayAgreement.Extension3 X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.IndependentVerticalDerivations g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.IndependentVerticalDerivations (g + 1) v' ∧ DerivationExtensionCompatible ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.InvolutiveVerticalDerivations g v → IsLieClosed (Submodule.span X'.K (Set.range v')))

def VolumeExcessExtensionMonotone : Prop := ∀ (X X' : GaussianRayAgreement) (ε : GaussianRayAgreement.Extension3 X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.Admissible4 g (G g) J → X'.Admissible4 g' (G g') J → X.RepresentsWithOpposite g Φ → X'.RepresentsWithOpposite g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.IndependentVerticalDerivations g v → X'.IndependentVerticalDerivations g' v' → DerivationExtensionCompatible ε v v' → X.symmetricTowerExcess E Φ v ≤ X'.symmetricTowerExcess E Φ' v' + G g'

def BracketBasisExistence : Prop := ∀ (X : GaussianRayAgreement) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.Size2 g → X.IndependentVerticalDerivations g v → n ≤ g → (∀ i, AlgOfSize2 g X.y (f i) ∧ AlgOfSize2 g X.y (γ i)) →
  IsLieClosed (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.IndependentVerticalDerivations (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    IsLieClosed (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, logDerivPairing f γ (b (.inl x)) = 0) ∧
    logDerivPairing f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, logDerivPairing f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => logDerivPairing f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def ContactApproximationTransfer : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.Admissible4 g (G g) J →
  X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g b → n ≤ g → (∀ i, AlgOfSize2 g X.y (f₀ i) ∧ AlgOfSize2 g X.y (γ₀ i)) → t ≠ 0 →
  IsLieClosed (Submodule.span X.K (Set.range b)) → (∀ x, logDerivPairing f₀ γ₀ (b (.inl x)) = 0) →
  logDerivPairing f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, logDerivPairing f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => logDerivPairing f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, logDerivPairing f γ (b x) = logDerivPairing f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k) ∧ AlgOfSize2 g X.y (γ k) ∧ placeNorm w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.volume3 E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.volume3 E Φ b + G g

def HeightFromLocalCombinations : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, placeNorm w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def ExistsRepresentingFamily : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (S : Finset X.K), X.Size2 g → IsAdmissible8 g X.y S →
  ∃ Φ, X.RepresentsWithOpposite (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def PivotNormalizationStatement : Prop := ∀ G G', Lift G G' → PivotNormalization2 G'
def DeterminantBoundsStatement : Prop := ∀ G G', Lift G G' → PivotNormalization2 G →
  LinearCombinationDetBound G' ∧ BilinearFormDetBound G' ∧ VolumeBaseChangeBound G'
def LimitInequalityStep : Prop := ProductFormulaProperties → LimitInequalityTransfer
def BoundedDerivationStatement : Prop := DerivationBasisExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → Size2.BoundedLinearSystemSolution G → BoundedDerivationFacts G'
def LocalVolumeStatement : Prop := ProductFormulaProperties → DerivationBasisExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G →
  BoundedDerivationFacts G → LocalVolumeFacts G'
def DerivationFrameExtensionReduction : Prop := DerivationBasisExpansion → LogJacobianBounds.DerivationBasisExtensionality → DerivationFrameExtension
def ExtensionMonotoneStep : Prop := DerivationBasisExpansion → LogJacobianBounds.DerivationBasisExtensionality → LimitInequalityTransfer → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → BoundedDerivationFacts G → LocalVolumeFacts G → VolumeBaseChangeBound G → VolumeExcessExtensionMonotone G'
def BracketBasisStatement : Prop := DerivationBasisExpansion → DerivationIndependence → DerivationRankStatement → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → BoundedDerivationFacts G → BracketBasisExistence G'
def ContactApproximationReduction : Prop := ProductFormulaProperties → LimitInequalityTransfer → DerivationIndependence → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  PlaceResidueProperties G → BoundedDerivationFacts G → LocalVolumeFacts G → LinearCombinationDetBound G → BilinearFormDetBound G → ContactApproximationTransfer G'
def HeightCombinationStatement : Prop := ProductFormulaProperties → HeightFromLocalCombinations
def SubsetBoundFromExtension : Prop := ∀ G, VolumeExcessExtensionMonotone G → TowerExcessComparison G
def SmallCombinationOrRowTransformReduction : Prop := ProductFormulaProperties → PadicMatrixStatement → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedDerivationFacts G →
  LocalVolumeFacts G → SmallCombinationOrRowTransform G'
def RankReductionStep : Prop := AdmissibleSpecializationTransfer → DerivationFrameExtension → HeightFromLocalCombinations → ExistsRepresentingFamily → ∀ G G₁ H G',
  TwoStageLift G G₁ H G' → Size2.BoxEstimates G → QuotientHeightBound G → PlaceResidueProperties G → BoundedDerivationFacts G → LocalVolumeFacts G →
  BracketBasisExistence G → VolumeExcessExtensionMonotone G → ContactApproximationTransfer G → RationalExtensionExistence G₁ H → RankReductionOfSmallCombination G G'

end ArithmeticCore.V.Main7.stages2
