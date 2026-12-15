/- Reading edition
Defines quantitative independence and clustering conditions for minimal conjugate vectors
and combines conditional integrality, determinant vanishing, and counting results to
obtain generator count estimates.
-/

module
public import P.AdditionalResults.B.BoundedDiscriminantPrimeSupportCount
public import P.Vojta.S.SharpDiscriminantHeightCompatibility
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddings

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Torsion2
open NumberField Module StatementData Filter Polynomial ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Compatibility

def FibreSumsVanish {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def CoprimeRadicalIntegral (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure MinimalIntegralPoint {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : FibreSumsVanish π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (FibreSumsVanish π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : CoprimeRadicalIntegral m (z 0)

structure ClusteredMinimalPoints {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, MinimalIntegralPoint m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def avoidsBoundedRelations {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def independentTupleSelection : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ avoidsBoundedRelations ρ e J t

def BallCellPartition : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def derivationPolynomialOnRoots : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def independentDerivationRows : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : TowerConstants2 K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def CoprimeIntegralityTransfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  CoprimeRadicalIntegral m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def kernelCongruenceIntegrality : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → RationalRowValuationBounds E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → CoprimeRadicalIntegral m (τ x) →
      (LocalCoefficientRepresentationBounds N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (LocalCoefficientRepresentationBounds N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def AsymptoticDeterminantVanishing : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (ClusteredMinimalPoints π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → RationalRowValuationBounds E (δ * J / 8) f μ →
    (∀ r j, FibreSumsVanish π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (LocalCoefficientRepresentationBounds N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (LocalCoefficientRepresentationBounds N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        LocalCoefficientRepresentationBounds N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure IndependentClusterSequence {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : ProductCompatibility
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : BoundedUltraproduct 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, ClusteredMinimalPoints π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  eventuallyApprox : ∀ e, ∀ᶠ i in 𝒮.U, avoidsBoundedRelations ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] IndependentClusterSequence.field IndependentClusterSequence.numberField

def clusterSequenceIndependence : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : IndependentClusterSequence k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.SmallHeight (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def noIndependentClusterSequence : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (IndependentClusterSequence k π δ c ρ)

def boundedClusterRelation : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), ClusteredMinimalPoints π δ c J m z → ¬ avoidsBoundedRelations ρ e J fun j => z (some j) 0

def minimalConjugateCountBound : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, MinimalIntegralPoint m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def DiscrPrimesRadical : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → CoprimeRadicalIntegral m (σ x)

def SmallGeneratorsExist : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, CoprimeRadicalIntegral m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, MinimalIntegralPoint m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def derivationRankReduction : Prop := LogJacobianBounds.DualDerivationsExist2 → Assumptions2.DerivationBasisExpansion → independentDerivationRows
def congruenceIntegralityReduction : Prop := FinitePlaceRamificationDiscriminantBounds → CoprimeIntegralityTransfer → kernelCongruenceIntegrality
def determinantVanishingReduction : Prop := BallCellPartition → kernelCongruenceIntegrality → AsymptoticDeterminantVanishing
def clusterIndependenceReduction : Prop := Assumptions2.PlaceResidueProperties → clusterSequenceIndependence
def clusterSequenceExclusionReduction : Prop := Assumptions2.PlaceResidueProperties → Assumptions2.FiniteSetPointRealization → AlgebraicRationalProductEmbedding → SimpleRootTowerLift → LogDerivativeExpansion2 →
  RationalRowTransformBound → derivationPolynomialOnRoots → independentDerivationRows → clusterSequenceIndependence → AsymptoticDeterminantVanishing → noIndependentClusterSequence
def clusterRelationReduction : Prop := BoundedUltraproductExists → noIndependentClusterSequence → boundedClusterRelation
def minimalConjugateCountReduction : Prop := BallCellPartition → independentTupleSelection → boundedClusterRelation → minimalConjugateCountBound
def minimalGeneratorReduction : Prop := ExistsIntegralGenerator → SmallGeneratorsExist
def CountingFieldsReduction : Prop := DiscrPrimesRadical → SmallGeneratorsExist → minimalConjugateCountBound → DedekindLocal.GeneratorCountEstimates

theorem generator_count_estimates (dual : LogJacobianBounds.DualDerivationsExist2) (expansion : Assumptions2.DerivationBasisExpansion) (values : Assumptions2.PlaceResidueProperties)
    (points : Assumptions2.FiniteSetPointRealization) (hInput42 : BoundedUltraproductExists) (logDeriv6 : AlgebraicRationalProductEmbedding) (expTower : SimpleRootTowerLift)
    (hLogNonneg12 : LogDerivativeExpansion2) (pole : RationalRowTransformBound) (slot_optional_label_card_le : FinitePlaceRamificationDiscriminantBounds) (theta : ExistsIntegralGenerator)
    (choice : independentTupleSelection) (slopeEstimate : BallCellPartition) (derivative : derivationPolynomialOnRoots) (radical : CoprimeIntegralityTransfer)
    (discriminant : DiscrPrimesRadical) (rank : derivationRankReduction) (genericLinearForm : congruenceIntegralityReduction)
    (hComponentAux5 : determinantVanishingReduction) (hFormula9 : clusterIndependenceReduction) (sequence : clusterSequenceExclusionReduction) (relation : clusterRelationReduction)
    (count : minimalConjugateCountReduction) (generated : minimalGeneratorReduction) (core : CountingFieldsReduction) : DedekindLocal.GeneratorCountEstimates :=
  core discriminant (generated theta) (count slopeEstimate choice (relation hInput42 (sequence values points logDeriv6 expTower
    hLogNonneg12 pole derivative (rank dual expansion) (hFormula9 values) (hComponentAux5 slopeEstimate (genericLinearForm slot_optional_label_card_le radical)))))

end ArithmeticCore.V.Torsion2
