/- Reading edition
Defines closure and specialization properties for bounded germ elements, including
polynomial evaluation, inversion, differentiation, coordinate derivation expansion and
admissibility restrictions.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

def GermArithmeticProperties : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.weightedSimplex X L f → 𝒢.weightedSimplex X' L' f) ∧
  (2 ≤ X → 𝒢.GridBoundary X L 𝒢.D ∧ ∀ i, 𝒢.weightedSimplex X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L →
    2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.weightedSimplex X L (y l)) → Small2 X (size L) P →
      𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval y P)) ∧
  (∀ f, 𝒢.Admissible4 a X L 0 → 𝒢.weightedSimplex X L f →
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.weightedSimplex X (L + endpointCutWeight a 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.Admissible4 a X L 2 → 𝒢.weightedSimplex X L f →
    (∀ i, 𝒢.weightedSimplex X L (v (𝒢.T i))) → 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v f)) ∧
  ∀ L' J, 𝒢.StronglyAdmissible a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → (L₁' ≤ L' → 𝒢.StronglyAdmissible a₁ X L₁ L₁' J) ∧
      (∀ k, L₁ + endpointCutWeight a₁ k ≤ L' → 𝒢.Admissible4 a₁ X L₁ k) ∧
      ∀ k, L₁ + endpointCutWeight a₁ k < L' → 𝒢.Admissible4 a₁ (X ^ 2 ^ size L₁) L₁ k

def WeightedMonotonicity : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L X' L' : ℕ) (f : 𝒢.K),
  1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.weightedSimplex X L f → 𝒢.weightedSimplex X' L' f

def GermCoordinateBounds : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ), 2 ≤ X →
  𝒢.GridBoundary X L 𝒢.D ∧ ∀ i, 𝒢.weightedSimplex X L (𝒢.T i)

def GermDerivationExpansion : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F)
  (d : Derivation ℚ 𝒢.K 𝒢.K), d = ∑ i, d (𝒢.T i) • 𝒢.D i

def WeightedPolynomialEvaluation : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (ι : Type)
  [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.weightedSimplex X L (y l)) → Small2 X (size L) P →
      𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval y P)

def WeightedSpecializationNonvanishing : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K),
  𝒢.Admissible4 a X L 0 → 𝒢.weightedSimplex X L f → f ≠ 0 → 𝒢.z.val f ≠ 0

def WeightedInverseClosure : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (X L : ℕ) (f : 𝒢.K), 1 ≤ X →
  𝒢.weightedSimplex X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) → 𝒢.weightedSimplex X (L + 1) f⁻¹

def SmallSimpleRelation : Prop := ∀ (X L s : ℕ) (K : Type) [Field K] [CharZero K] (T : Fin s → K)
  (f : K), AlgebraicIndependent ℚ T → 2 ≤ X → Sized2 X L T f →
    ∃ Q : MvPolynomial (Option (Fin s)) ℤ, Small2 X (size (L + 1)) Q ∧
      (∀ o, Small2 X (size (L + 1)) (pderiv o Q)) ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) Q = 0 ∧
      aeval (fun o : Option (Fin s) ↦ o.elim f T) (pderiv none Q) ≠ 0

def PolynomialRelationChainRule : Prop := ∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ]
  (y : σ → K) (f : K) (Q : MvPolynomial (Option σ) ℤ) (d : Derivation ℚ K K),
  aeval (fun o : Option σ ↦ o.elim f y) Q = 0 →
    d f * aeval (fun o : Option σ ↦ o.elim f y) (pderiv none Q) =
      -∑ i, d (y i) * aeval (fun o : Option σ ↦ o.elim f y) (pderiv (some i) Q)

def WeightedDerivativeClosure : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L : ℕ) (f : 𝒢.K)
  (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.Admissible4 a X L 2 → 𝒢.weightedSimplex X L f →
    (∀ i, 𝒢.weightedSimplex X L (v (𝒢.T i))) → 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v f)

def AdmissibleSpecializationRestriction : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.StronglyAdmissible a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧
    ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ → L₁' ≤ L' → 𝒢.StronglyAdmissible a₁ X L₁ L₁' J

def LocalRealizabilityFromAdmissibility : Prop := ∀ (F : Type) [Field F] (𝒢 : Germ F) (a X L L' : ℕ) (J : ℝ),
  𝒢.StronglyAdmissible a X L L' J → ∀ a₁ L₁ k, 𝒢.s ≤ a₁ → a₁ ≤ L₁ →
    (L₁ + endpointCutWeight a₁ k ≤ L' → 𝒢.Admissible4 a₁ X L₁ k) ∧
    (L₁ + endpointCutWeight a₁ k < L' → 𝒢.Admissible4 a₁ (X ^ 2 ^ size L₁) L₁ k)

def WeightedEvaluationFromSizeBounds : Prop := SizedClosureProperties → WeightedPolynomialEvaluation
def DerivationExpansionFromExtensionality : Prop := LogJacobianBounds.DerivationBasisExtensionality → GermDerivationExpansion
def DerivativeClosureFromGermBounds : Prop := WeightedMonotonicity → GermCoordinateBounds → GermDerivationExpansion →
  WeightedPolynomialEvaluation → WeightedSpecializationNonvanishing → WeightedInverseClosure → SmallSimpleRelation → PolynomialRelationChainRule → WeightedDerivativeClosure
def GermArithmeticFromBasicBounds : Prop := LogJacobianBounds.DerivationBasisExtensionality → SizedClosureProperties → GermArithmeticProperties

end ArithmeticCore.V.AtlasAssembly
