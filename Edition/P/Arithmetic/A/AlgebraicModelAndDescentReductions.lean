/- Reading edition
Defines bounded algebraic lifts and polynomial representations, then formulates reductions
from algebraic size estimates to factorization, coordinate descent and Jacobian exchange
statements.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial IntermediateField

structure IntegralSpecializationData (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : IntegralFunctionRing s
  hΘ : HasComplexGrowthBound X b Θ ∧ (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b
  χ : IntegralFunctionRing s →+* ℂ
  hχ : ∀ i, χ (integralClosureInclusion (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → IntegralFunctionRing s
  hy : ∀ i, (y i : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ ∧ HasComplexGrowthBound X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : IntegralFunctionRing s
  hζ : (ζ : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : FunctionFieldAlgebraicClosure s) / g₀) P = ((integralClosureInclusion (MvPolynomial.X j) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s)

def BoundedPrimitiveElement (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → IntegralFunctionRing s), 2 ≤ X → n ≤ b → (∀ k, HasComplexGrowthBound X b (g k)) →
    Module.finrank (RationalFunctionField4 s) (adjoin (RationalFunctionField4 s) (Set.range fun k => (g k : FunctionFieldAlgebraicClosure s))) ≤ b →
    ∃ Θ : IntegralFunctionRing s, HasComplexGrowthBound X (G b) Θ ∧ (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯

def IntegralTupleConstruction (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : SumProductState X b s r (lmulCharpolyCoeffs d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (IntegralSpecializationData X (G b) s d S.leftCoordinateMap fun i => σ i x₀)

structure BoundedFieldPresentation (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : IntegralFunctionRing s) (f : Φ → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) where
  dl : IntegerPolynomialRing s
  δ : IntegerPolynomialRing s
  el : Φ → Polynomial (IntegerPolynomialRing s)
  small : Small2 X b dl ∧ Small2 X b δ ∧ SmallUnivariate X b (minpoly (IntegerPolynomialRing s) Θ) ∧
    ∀ φ, SmallUnivariate X b (el φ) ∧ SmallUnivariate X b (minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((integralClosureInclusion dl : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) * (f φ : FunctionFieldAlgebraicClosure s) = (Polynomial.aeval Θ (el φ) : IntegralFunctionRing s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = coordinateVariable2 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (theta4 : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (IntegerPolynomialRing s) Θ).eval₂ (aeval T').toRingHom theta4 = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom theta4) →
    IsUnit ((minpoly (IntegerPolynomialRing s) Θ).derivative.eval₂ (aeval T').toRingHom theta4) ∧
    (∀ φ, (minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom theta4) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : IntegralFunctionRing s →+* ℂ, χ (integralClosureInclusion δ) ≠ 0 → ∀ φ,
    ((minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (el φ))).map (χ.comp integralClosureInclusion)).Separable ∧
    ∀ c, ((minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (el φ))).map (χ.comp integralClosureInclusion)).IsRoot c →
      ∃ ϑ, ((minpoly (IntegerPolynomialRing s) Θ).map (χ.comp integralClosureInclusion)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp integralClosureInclusion) ϑ

def BoundedPresentationExists (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : IntegralFunctionRing s) (f : Φ → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → HasComplexGrowthBound X b Θ → (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b → (∀ φ, HasBoundedFractionRepresentation X b (f φ)) →
    Nonempty (BoundedFieldPresentation X (G b) Θ f)

def cellEvaluation {s : ℕ} {K : IntermediateFunctionField s} {CellAssignment : Type} (v : CellAssignment → K) (β : Fin s → Option CellAssignment) (i : Fin s) : K :=
  (β i).elim (coordinateVariable2 K i) v

def BoundedMinorRelations (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (CellAssignment : Type) [Fintype CellAssignment] [DecidableEq CellAssignment] (Θ : IntegralFunctionRing s) (𝒟 : CoordinateDerivations (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯)
    (v : CellAssignment → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯), 2 ≤ X → 0 < s → s ≤ b → HasComplexGrowthBound X b Θ →
    (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b → (∀ a, HasBoundedFractionRepresentation X b (v a)) →
    ∃ (S : Finset (Fin s → Option CellAssignment)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (cellEvaluation v β) ≠ 0 ∧ Small2 X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (cellEvaluation v (par β)) * aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (coordinateVariable2 _ (pos β)) (cellEvaluation v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (cellEvaluation v β))) ∧
      ∀ H : Fin s → CellAssignment, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def BlockOperationsPreserveSubring : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : OrbitIndex d, (b.base_proof ζ x, b.base_proof ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.orbitDerivativeRow ζ x g j, b.orbitDerivativeRow ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → OrbitIndex d, (∀ a, (((H a).base_proof ζ x)⁻¹, ((H a).base_proof ζ' x')⁻¹) ∈ Γ) →
      (jacobian5 ζ x g H, jacobian5 ζ' x' g' H) ∈ Γ

def BlockDerivativeAndJacobian : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : OrbitIndex d) j, D j (b.base_proof ζ x) = b.orbitDerivativeRow ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → OrbitIndex d, (∀ a, (H a).base_proof ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * jacobian5 ζ x (fun i j => D j (x i)) H

def BoundedBlockPolynomials (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : OrbitIndex d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, Small2 2 (G d) P ∧ Small2 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.base_proof ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def BoundedGaloisFieldExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def NonzeroMinorOfSpanningRows : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def EmbeddingHeightEstimate : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def effectiveBoundReduction : Prop := EmbeddingHeightEstimate → HoldsEventually RestrictedCoordinateHeightBound

def FactorizationFromAlgebraicInputs : Prop :=
  EmbeddingHeightEstimate → ComplexSpecializationExists → ComplexGrowthBoundProperties → MonicRootGrowthBound → MonicFactorizationLifting → HoldsEventually BoundedPrimitiveElement →
    HoldsEventually IntegralTupleConstruction

def RepresentationFromIntegralBounds : Prop :=
  ComplexGrowthBoundProperties → ComplexSpecializationExists → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds → HoldsEventually BoundedCommonDenominatorRepresentation

def FieldBoundsFromAlgebraicInputs : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → MinpolyAndComplementaryFactorBounds → DerivationChainRule → HoldsEventually BoundedFractionOperations

def NonzeroPartialRelationsOfGrowthBounds : Prop :=
  ComplexGrowthBoundProperties → ComplexSpecializationExists → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds → DerivationChainRule → HoldsEventually BoundedRelationWithNonzeroPartials

def MinorRelationsOfNonzeroPartials : Prop := DerivationChainRule → HoldsEventually BoundedRelationWithNonzeroPartials → HoldsEventually BoundedMinorRelations

def PresentationFromAlgebraicInputs : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → ComplexSpecializationExists → MonicRootGrowthBound → MonicFactorizationLifting → PolynomialRootLifting → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds →
    HoldsEventually BoundedCommonDenominatorRepresentation → HoldsEventually BoundedPresentationExists

def specializationFromInputs : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → ComplexSpecializationExists → MonicRootGrowthBound → MonicFactorizationLifting → PolynomialRootLifting → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds →
    HoldsEventually BoundedRelationDescent

end ArithmeticCore.UniformSelection.PolyNorms
