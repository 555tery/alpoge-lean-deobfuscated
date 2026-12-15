/- Reading edition
Defines quantitative models and reduction steps for polynomial relations, smoothness,
specialization, and integral closure, with a computable growth bound obtained by six
iterations.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev rationalAdjoin (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def adjoinWithInverse (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev differenceChartEquations (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def stableLead (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (differenceChartEquations w).map (castPoly2 k) ⊔ Ideal.span {castPoly2 k u - C ω}

structure ImportedModel (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded2 g (base k)) ∧ Bounded2 g prim ∧
    (∀ l, UnivariateCoefficientBound g (eqn l) ∧ UnivariateCoefficientBound g (num l)) ∧ UnivariateCoefficientBound g minimal ∧ Bounded2 g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  lead_pos : 0 < lead
  monic2 : ∀ l, (eqn l).Monic
  eqnEval : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ differenceChartEquations w
  minimal_monic : minimal.Monic
  minimal_dvd : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ differenceChartEquations w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ differenceChartEquations w
end

def BoundedGeneratorsAfterInvertingFactorial (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded2 g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def BoundedImportedModel : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.StructuralData g w →
  Nonempty (ImportedModel (G g) w)

def BoundedDifferenceChartEquations : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.StructuralData g w →
  BoundedGeneratorsAfterInvertingFactorial (G g) (differenceChartEquations w)

def BoundedRelationMatrix : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.StructuralData g w → E.StructuralData g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    Small2 (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def EquivariantFiltrationPair : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.StructuralData g w → E.StructuralData g v → E.StructuralData g x → card κ ≤ g →
  (∃ a : κ → rationalAdjoin w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, Bounded2 (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def BoundedLocalizedRelationGenerators : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.StructuralData g w → E.StructuralData g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, Bounded2 (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → adjoinWithInverse N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → adjoinWithInverse N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def SmoothnessAfterInverting : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.StructuralData g w → E.StructuralData g z → Algebra.FormallySmooth (rationalAdjoin w) (Algebra.adjoin (rationalAdjoin w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (adjoinWithInverse N w) (Algebra.adjoin (adjoinWithInverse N w) (Set.range z))

def IrreducibilityUnderSpecialization : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → UnivariateCoefficientBound g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def PrimeFiberAndRegularityTransfer : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.StructuralData g w → Bounded2 g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ differenceChartEquations w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (stableLead w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (stableLead w u ω).IsPrime ∧
    ∀ h, Bounded2 g h → h ∉ differenceChartEquations w → castPoly2 k h ∉ stableLead w u ω ∧ ∀ h', Bounded2 g h' →
      (∀ x ∈ rationalAdjoin w, aeval w h' * x / aeval w h ∈ rationalAdjoin w → x / aeval w h ∈ rationalAdjoin w) →
        ∀ x, castPoly2 k h' * x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h} → x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h}

def BoundedIntegralClosureGenerators : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.StructuralData g w →
  ∃ z : Fin (G g) → E.K, E.StructuralData (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (rationalAdjoin w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (rationalAdjoin w) x → x ∈ Submodule.span (rationalAdjoin w) (Set.range z)

section FieldSetup
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def ProofSteps (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def principalRadical (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def multiplierSet (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end FieldSetup

def ForFiniteOrdersWithDenominator (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def RadicalTraceCriterion : Prop := ForFiniteOrdersWithDenominator fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ principalRadical O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def RadicalMultiplierEnlargement : Prop := ForFiniteOrdersWithDenominator fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = multiplierSet (principalRadical O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (ProofSteps O.toSubmodule → ProofSteps O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def BoundedModuleChainStabilization : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, ProofSteps (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def BoundedRadicalMultiplierGenerators : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.StructuralData g z → Bounded2 g D → D ≠ 0 → (O : Set E.K) = Submodule.span (rationalAdjoin E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (rationalAdjoin E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.StructuralData (G g) z' ∧ (Submodule.span (rationalAdjoin E.y) (Set.range z') : Set E.K) =
    multiplierSet {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def GeometricBoundProperties : Prop := BoundedDifferenceChartEquations G ∧ EquivariantFiltrationPair G ∧ BoundedLocalizedRelationGenerators G ∧ SmoothnessAfterInverting G ∧ PrimeFiberAndRegularityTransfer G ∧ BoundedIntegralClosureGenerators G

def TranscendenceBasisAlgSize : Prop := Size2.BoxEstimates G ∧ Size2.IntegralNormalization2 G

def BoundedRelativeNormalization : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.StructuralData g c → E.StructuralData g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.StructuralData (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def BoundedPrimitiveElement3 : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.StructuralData g c → E.StructuralData g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def PolynomialBoundOfEvaluationSize : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  AlgOfSize2 g E.y (aeval E.y q) → Bounded2 (G g) q

def RelativeNormalizationOfSizeEstimates : Prop := ∀ G G', IteratedLift 1 G G' → Size2.ArithmeticSizeBounds G → Size2.RelativeSimpleRelationBound G → BoundedRelativeNormalization G'
def PrimitiveElementOfSizeEstimates : Prop := ∀ G G', Lift G G' → Size2.QuotientClosure G → Size2.RelativeSimpleRelationBound G → BoundedPrimitiveElement3 G'
def PolynomialBoundOfLift : Prop := ∀ G G', Lift G G' → PolynomialBoundOfEvaluationSize G'
def ImportedModelOfSizeEstimates : Prop := ∀ G G', Lift G G' → TranscendenceBasisAlgSize G → BoundedRelativeNormalization G → BoundedPrimitiveElement3 G → PolynomialBoundOfEvaluationSize G →
  BoundedImportedModel G'
def BoundedRelationsOfModel : Prop := ∀ G G', Lift G G' → PolynomialBoundProperties2 G → BoundedImportedModel G → BoundedDifferenceChartEquations G'
def RelationMatrixOfSizeEstimates : Prop := ∀ G G', Lift G G' → TranscendenceBasisAlgSize G → BoundedRelationMatrix G'
def EquivariantFiltrationOfMatrixBounds : Prop := ∀ G G', Lift G G' → PolynomialBoundProperties2 G → BoundedDifferenceChartEquations G → BoundedRelationMatrix G → EquivariantFiltrationPair G'
def LocalizedRelationsOfMatrixBounds : Prop := ∀ G G', Lift G G' → PolynomialBoundProperties2 G → BoundedDifferenceChartEquations G → BoundedRelationMatrix G → BoundedLocalizedRelationGenerators G'
def SmoothnessOfBoundedRelations : Prop := ∀ G G', Lift G G' → PolynomialBoundProperties2 G → BoundedDifferenceChartEquations G → SmoothnessAfterInverting G'
def IrreducibilityTransferOfLift : Prop := ∀ G G', Lift G G' → FactorialIdealMembership G → IrreducibilityUnderSpecialization G'
def PrimeFiberTransferOfModel : Prop := ∀ G G', Lift G G' → TranscendenceBasisAlgSize G → PolynomialBoundProperties2 G → BoundedImportedModel G → BoundedDifferenceChartEquations G → EquivariantFiltrationPair G →
  IrreducibilityUnderSpecialization G → PrimeFiberAndRegularityTransfer G'
def MultiplierBoundsOfTraceCriterion : Prop := RadicalTraceCriterion → ∀ G G', Lift G G' → TranscendenceBasisAlgSize G → BoundedLocalizedRelationGenerators G → BoundedRadicalMultiplierGenerators G'
def IntegralClosureOfMultiplierBounds : Prop := RadicalMultiplierEnlargement → BoundedModuleChainStabilization → ∀ G G', IteratedLift 1 G G' → TranscendenceBasisAlgSize G → BoundedImportedModel G → BoundedRadicalMultiplierGenerators G →
  BoundedIntegralClosureGenerators G'

def sixfoldJumpGrowth : ℕ → ℕ := jump2^[6] fun b => (b + 2) ^ (b + 2)

def QuantitativeInputs : Prop := SyzygyBoundAllDims ∧ Good sixfoldJumpGrowth ∧ Computable sixfoldJumpGrowth ∧ (∀ g, sixfoldJumpGrowth g ≤ ack 11 (g + 5)) ∧
  HoldsAbove sixfoldJumpGrowth fun G => TranscendenceBasisAlgSize G ∧ PolynomialBoundProperties2 G ∧ GeometricBoundProperties G

end ArithmeticCore.Specialization12
