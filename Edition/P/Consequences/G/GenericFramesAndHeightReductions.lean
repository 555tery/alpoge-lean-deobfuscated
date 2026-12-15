/- Reading edition
Defines generic derivation frames, arithmetic smallness and conditional reductions linking
logarithmic Jacobian estimates to derivative, divisor and codimension-two height bounds.
-/

module
public import P.Consequences.L.LogFormGenericityAndHeightStatements
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2 ArithmeticCore.V

structure importedLogForms.GenericFrame {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  inChart : ω.InChart2 o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  coeffEq : ∀ i a, ω.value2 a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def importedLogForms.Small2 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], ArithmeticCore.V.RationalPoint2 K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : ArithmeticCore.V.RationalPoint2 K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.boundaryCount2 (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def GenericFrameExistence : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
      Nonempty (ω.GenericFrame o ξ)

def GenericFrameExistenceReduction : Prop := ClosedSubgroupFiniteIndexModel → UsesStepsOfStabilizerClosure → GenericFrameExistence

def LinearLogJacobianHeightBound : Prop := LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)

def LocalLogJacobianSumRepresentation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.GenericFrame o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.Small2 ξ fun F _ _ z t => ∃ a b, t = placeLogSum (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def LocalDerivativeReduction : Prop := LinearLogJacobianHeightBound → LocalLogJacobianSumRepresentation

def ValuationWitnessHeightEstimate : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.GenericFrame o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.HasValuationDerivativeWitness o ξ σ → ∃ N : ℕ, ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def ValuationWitnessHeightReduction : Prop := LocalLogJacobianSumRepresentation → ValuationWitnessHeightEstimate

def LocalCodimensionTwoEstimate : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.GenericFrame o ξ), ω.Spanning2 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def LocalCodimensionTwoReduction : Prop := LocalLogJacobianSumRepresentation → LocalCodimensionTwoEstimate

def LocalReducedDivisorEstimate : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : importedLogForms ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.GenericFrame o ξ), ω.Spanning2 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def LocalReducedDivisorReduction : Prop := LocalLogJacobianSumRepresentation → LocalCodimensionTwoEstimate → LocalReducedDivisorEstimate

def HomogeneousGenericPoints : Prop := GenericFrameExistence → ValuationWitnessHeightEstimate → LocalReducedDivisorEstimate → CosetOrHeightBound → ReducedDivisorHeightBound

def CodimensionTwoHeightTransfer : Prop := GenericFrameExistence → ValuationWitnessHeightEstimate → LocalCodimensionTwoEstimate → CosetOrHeightBound → CodimensionTwoHeightBound

def EmptyBoundaryWitnessReduction : Prop := GenericFrameExistence → DerivativeWitnessOfEmptyBoundary

end ArithmeticResults.LogCotangent2
