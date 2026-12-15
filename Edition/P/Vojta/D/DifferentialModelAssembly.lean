/- Reading edition
Defines the algebraic and matrix exchange hypotheses and combines them with relation
transfer and model construction implications to derive the final conditional result.
-/

module
public import P.Vojta.P.PeriodRepresentationReductionChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def differenceChartEquations {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def frameValues {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMinimalForEvaluation {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalCoeffPoly c x ϑ a = 0 → ∀ k, evaluationHom2 c x (a.coeff k) = 0

def SatisfiesFrameIdentities {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evaluationHom2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evaluationHom2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evaluationHom2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def FiniteOverFrameGenerators : Prop := ∀ (X : DerivationFrame) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def HasSimpleRootGenerator : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ evalCoeffPoly c x ϑ W = 0 ∧
      evalCoeffPoly c x ϑ (Polynomial.derivative W) ≠ 0 ∧ IsMinimalForEvaluation c x ϑ W ∧
      ∀ y : K, ∃ q a, evaluationHom2 c x q ≠ 0 ∧ evaluationHom2 c x q * y = evalCoeffPoly c x ϑ a

def IndependentRelationsSpecialize : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    VanishesOnIdeal (differenceChartEquations c) c' → ∀ f, evaluationHom2 c x f = 0 → evaluationHom2 c' x' f = 0

def FrameRelationsSpecialize : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMinimalForEvaluation c x ϑ W →
  evalCoeffPoly c x ϑ W = 0 → (∀ f, evaluationHom2 c x dl * v f = evalCoeffPoly c x ϑ (el f)) →
  (∀ f, evaluationHom2 c x f = 0 → evaluationHom2 c' x' f = 0) → IsUnit (evaluationHom2 c' x' dl) → evalCoeffPoly c' x' Θ W = 0 →
  (∀ f, evaluationHom2 c' x' dl * v' f = evalCoeffPoly c' x' Θ (el f)) →
    VanishesOnIdeal (differenceChartEquations (frameValues c x ϑ v)) (frameValues c' x' Θ v')

def FrameIdentitiesSpecialize : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  VanishesOnIdeal (differenceChartEquations (frameValues c T ϑ v)) (frameValues c' T' Θ v') → SatisfiesFrameIdentities 𝓜 e c T ϑ v →
    SatisfiesFrameIdentities 𝓜 e c' T' Θ v'

def HasRelationWithNonzeroPartial : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def CanClearPolynomialAndPartialDenoms : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, evaluationHom2 c x P' = q * aeval x P ∧ ∀ i, evaluationHom2 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def LogJacobianExchangeRelation : Prop := ∀ (X : DerivationFrame) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    logJacobianDet X.D η ≠ 0 → logJacobianDet X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      evaluationHom2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      logJacobianDet X.D η' * η' i₀ * evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(logJacobianDet X.D η * η i₀ * evaluationHom2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def NonsingularColumnExchange : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def WittFrame : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, logJacobianDet X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ logJacobianDet X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, logJacobianDet X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def HasGaussianFiltrationModel : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, logJacobianDet X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ImportedModel γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), ModelRelationsHold 𝓜 (differenceChartEquations c) ∧ HasCoordinateWitnesses 𝓜 (differenceChartEquations c) ∧
        evaluationHom2 c X.T 𝓜.dl ≠ 0 ∧ evalCoeffPoly c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, evaluationHom2 c X.T 𝓜.dl * v f = evalCoeffPoly c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.twistedBlock β') * logJacobianDet X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def ExchangeRelationOfAlgebraicInputs : Prop := HasRelationWithNonzeroPartial → CanClearPolynomialAndPartialDenoms → LogJacobianExchangeRelation

def ExchangeTreeOfMixedDeterminants : Prop := NonsingularColumnExchange → WittFrame

def FrameReductionImplication : Prop := FiniteOverFrameGenerators → HasSimpleRootGenerator → IndependentRelationsSpecialize → FrameRelationsSpecialize →
  FrameIdentitiesSpecialize → LogJacobianExchangeRelation → WittFrame → HasGaussianFiltrationModel

def ConclusionOfFiltrationModel : Prop := HasGaussianFiltrationModel → FieldTransferStep

theorem conclusion_of_differential_inputs (finite : FiniteOverFrameGenerators) (generator : HasSimpleRootGenerator) (free : IndependentRelationsSpecialize)
    (cover : FrameRelationsSpecialize) (identities : FrameIdentitiesSpecialize) (separable : HasRelationWithNonzeroPartial)
    (integral : CanClearPolynomialAndPartialDenoms) (auxiliary : NonsingularColumnExchange) (exchange : ExchangeRelationOfAlgebraicInputs) (tree : ExchangeTreeOfMixedDeterminants)
    (model : FrameReductionImplication) (gate : ConclusionOfFiltrationModel) : FieldTransferStep :=
  gate (model finite generator free cover identities (exchange separable integral) (tree auxiliary))

end ArithmeticCore.V.Derivations2
