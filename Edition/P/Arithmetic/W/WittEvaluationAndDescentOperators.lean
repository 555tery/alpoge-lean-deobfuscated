/- Reading edition
Defines Witt evaluation of integer polynomials, relation spans and descent operators, and
states nullstellensatz, remainder, expansion and lifted relation propositions used for
Frobenius elimination.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements
public import P.Arithmetic.Q.QuantitativeWittRelationInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex pull QuantitativeInputs)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def wittEvalPoly (f : MvPolynomial ι ℤ) : WittVector p (JetCoeffIndex K 2 ι) := aeval (wittVariables p (fun _ : ι => 2) K) f

def wittEvalZeroPow (f : MvPolynomial ι ℤ) : JetCoeffIndex K 2 ι := (wittEvalPoly p K f).coeff 0 ^ p

def relationIdealSpan (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (JetCoeffIndex K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (wittEvalPoly p K (ρ i)).coeff j} * weightAtMost p _ K 1 b

def weightedRelationSpace2 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (JetCoeffIndex K 2 ι) :=
  relationSpace p K 2 b (fun i => wittEvalPoly p K (ρ i)) * weightAtMost p _ K 1 b

structure IsBoundedDescentOperator (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : JetCoeffIndex K 2 ι →ₗ[K] JetCoeffIndex K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weightAtMost p _ K τ γ,
    𝒯 A ∈ weightAtMost p _ K τ (γ + t * t₀)
  mapMulLeft : ∀ h A, 𝒯 (wittEvalZeroPow p K h * A) = wittEvalZeroPow p K h * 𝒯 A
  value : ∀ x : CoordinateFamily p ι K, isNondegenerateWittPoint (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ relationIdealSpan p K ρ b, 𝒯 A ∈ weightedRelationSpace2 p K ρ (b + t)
end Defs

def HasBoundedPolynomialShifts {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def wittEvalProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (wittEvalPoly p K f).coeff 0 ∈ weightAtMost p _ K τ (c * t / p) ∧ (wittEvalPoly p K f).coeff 1 ∈ weightAtMost p _ K τ (c * t)) ∧
  wittEvalZeroPow p K f = wittFrobeniusSubstitution p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S), ∀ j < 2,
    ev K _ x ((wittEvalPoly p K f).coeff j) = (aeval x f).coeff j

def nullstellensatzSimpleRoots : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def reducedRemainderZero : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def operatorExists : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), HasBoundedPolynomialShifts ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (wittEvalPoly p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, IsBoundedDescentOperator p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def descentDataBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
  HasBoundedPolynomialShifts 𝒟.rel 𝒟.derivativeProduct (G g) ∧ (∀ l, Bounded2 (G g) (𝒟.rel l)) ∧ Bounded2 (G g) 𝒟.derivativeProduct ∧ Bounded2 (G g) 𝒟.lead

def BoundedSecondCoordinateElimination : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weightAtMost p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ weightAtMost p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      wittEvalZeroPow p K 𝒟.derivativeProduct ^ g * A - A' ∈ relationIdealSpan p K 𝒟.rel (G g)

def BoundedZeroCoordinateRemainder : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weightAtMost p (fun _ : ι => 2) K 1 g,
    ∃ r : JetCoeffIndex K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      wittEvalZeroPow p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (wittEvalPoly p K (𝒟.rel l)).coeff 0) * weightAtMost p _ K 1 (G g)

def BoundedWittNullstellensatz : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ weightAtMost p (fun _ : ι => 2) K 1 g, (∀ x : CoordinateFamily p ι K, isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      wittEvalZeroPow p K 𝒟.E ^ e * A ∈ relationIdealSpan p K 𝒟.rel (G g)

def BoundedNonvanishingDescent : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (g : ℕ), 𝒟.Bounds19 g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : JetCoeffIndex K 2 ι) (x₀ : CoordinateFamily p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ weightAtMost p _ K τ γ → P ∈ weightAtMost p _ K 1 g → R ∈ weightAtMost p _ K 1 g →
      (∀ x : CoordinateFamily p ι K, isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : JetCoeffIndex K 2 ι, Y ∈ weightAtMost p _ K τ (a * γ + t * t₀) ∧ Y ∈ weightAtMost p _ K 1 k ∧ B ∈ weightAtMost p _ K 1 k ∧
        wittEvalZeroPow p K 𝒟.E ^ e * (Y - wittEvalZeroPow p K (X u) ^ a * B) ∈ weightedRelationSpace2 p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def augmentedRelations2 {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def liftedRelationBound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → JetCoeffIndex K 2 ι), (∀ i, Y i ∈ weightAtMost p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weightAtMost p _ K 1 k ∧ B i ∈ weightAtMost p _ K 1 k ∧
      wittEvalZeroPow p K E ^ e * (Y i - wittEvalZeroPow p K (X u) ^ a * B i) ∈ weightedRelationSpace2 p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, wittFrobeniusSubstitution p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => wittVariables p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (augmentedRelations2 ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, wittFrobeniusSubstitution p _ K (X (.inr 2, i))) ^ 1) 1

def descentBoundsFromLift : Prop := ∀ G G', Lift G G' → descentDataBounds G'
def operatorFromEval : Prop := wittEvalProperties → operatorExists
def derivativeReductionStep : Prop := wittEvalProperties → ∀ G G', Lift G G' → descentDataBounds G → BoundedSecondCoordinateElimination G'
def remainderReductionStep : Prop := wittEvalProperties → pseudoDivisionBound → ∀ G G', Lift G G' → descentDataBounds G → BoundedZeroCoordinateRemainder G'
def WittNullstellensatzOfReductions : Prop := wittEvalProperties → henselLiftStatement → nullstellensatzSimpleRoots → reducedRemainderZero → ∀ G G', Lift G G' →
  descentDataBounds G → BoundedSecondCoordinateElimination G → BoundedZeroCoordinateRemainder G → BoundedWittNullstellensatz G'
def DescentOfOperatorAndNullstellensatz : Prop := wittEvalProperties → operatorExists → ∀ G G', Lift G G' → descentDataBounds G → BoundedWittNullstellensatz G → BoundedNonvanishingDescent G'
def liftedRelationStep : Prop := QuantitativeInputs → wittEvalProperties → ∀ G G', Lift G G' → liftedRelationBound G'

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
