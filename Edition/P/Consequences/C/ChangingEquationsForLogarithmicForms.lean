/- Reading edition
Defines conditions for transferring generic differential identities to tangent vectors,
scaling polynomials to bounded size, and reconstructing logarithmic forms from alternative
projective equations.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization16

def ProductCompatibility.DefinesVanishingIdeal (S : ProductCompatibility) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.RationalPoint2 S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def GenericRelationsOnTangents : Prop :=
  ∀ (S : ProductCompatibility), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsGenericPoint2 o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    Homogeneous2 ρ₁ → S.DefinesVanishingIdeal ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      IsTangentData ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def UniformPolynomialScaling : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    Exceptional2 g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → coeffHeight2 p ≤ g → Sized2 (G g) θ (C (N : k) * p)

def BoundedLogFormReconstruction : Prop :=
  ∀ (S : ProductCompatibility), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsGenericPoint2 o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → Exceptional2 g (fun _ : Unit => θ) → m + n + S.r ≤ g → Homogeneous2 ρ₁ →
    S.DefinesVanishingIdeal ρ₁ → (∀ i, Sized2 g θ (ρ₁ i)) → (∀ j l, ∃ q, Bounded2 g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.RationalPoint2 S.E) x y, P.Has2 x → Q.Has2 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).Has2 fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : importedLogForms ρ₁) (G₁ : ω₁.importedGroupLaw) (e : S.G.RationalPoint2 S.E ≃+ G₁.RationalPoint2 S.E), ω₁.Spanning2 ∧ ω₁.Closed2 ∧
      (∀ b, ω₁.Λ b = ∅) ∧ DataOfSize2 (G g) θ ρ₁ ω₁ ∧ G₁.LawsOfSize2 g θ ∧ ω₁.IsGenericPoint2 o ζ ∧
      ∀ P x, (e P).Has2 x ↔ P.Has2 x

def GenericRelationsOnTangentsReduction : Prop := ClosedSubgroupFiniteIndexModel → GenericFrameExistence → GenericRelationsOnTangents
def BoundedPolynomialLift : Prop := ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → UniformPolynomialScaling G'
def NormalizedFormTransfer : Prop := GenericFrameExistence → GenericRelationsOnTangents → ∀ G G', IteratedLift 1 G G' → QuantitativeInputs G → AdditionLawIdentities G →
  UniformPolynomialScaling G → BoundedLogFormReconstruction G'

end ArithmeticResults.LogCotangent2
