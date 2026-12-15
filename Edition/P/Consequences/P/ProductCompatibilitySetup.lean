/- Reading edition
Sets up a structure bundling a number field, homogeneous group law and closure, with
notions of divisible subgroups, Frobenius lifts, log derivatives, generic points,
specialisation stabilisers, integrality and good reduction.
-/

module
public import P.Consequences.I.IntegralDivisionAndCosetFiniteness
public import P.Consequences.L.LogCotangentSpecializationStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial Pointwise

structure ProductCompatibility : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : Homogeneous2 ρ
  ω : importedLogForms ρ
  G : ω.importedGroupLaw
  spanning : ω.Spanning2
  closed : ω.Closed2
  E : Type
  [fieldExt : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] ProductCompatibility.field ProductCompatibility.numberField ProductCompatibility.fieldExt ProductCompatibility.algebra ProductCompatibility.closure

def isDivisibleSubgroup {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def coprimeToCyclotomic (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def isFrobeniusLift {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def finiteValueGroupSegment {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace ProductCompatibility
variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def act2 (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.RationalPoint2 S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.RationalPoint2 S.E →+ S.G.RationalPoint2 K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def logDerivative (D : Derivation S.E K K) (P : S.G.RationalPoint2 K) (a : Fin S.ω.g) : K :=
  S.G.tripleForm S.homogeneous a (D.restrictScalars S.k) P

def Generates2 (P : S.G.RationalPoint2 K) : Prop :=
  ∃ o ξ, S.ω.InChart2 o ξ ∧ P.Has2 ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def specialisations (P : S.G.RationalPoint2 K) : Set (S.G.RationalPoint2 S.E) := {p | P.Specialises2 S.E p}

def specialisationStabilizer (P : S.G.RationalPoint2 K) : AddSubgroup (S.G.RationalPoint2 S.E) := AddAction.stabilizer (S.G.RationalPoint2 S.E) (S.specialisations P)

def zariskiDominated (A : Set (S.G.RationalPoint2 S.E)) (δ : S.G.RationalPoint2 K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def isDenseSpecialisationSet (P : S.G.RationalPoint2 K) (A : Set (S.G.RationalPoint2 S.E)) : Prop := A ⊆ S.specialisations P ∧ S.zariskiDominated A P

def UsesStepsOf (P : S.G.RationalPoint2 K) (δ : S.G.RationalPoint2 L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.logDerivative D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.logDerivative D δ a = 0

def isGenericDivisibleSubgroup (H₀ H : AddSubgroup (S.G.RationalPoint2 S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ isDivisibleSubgroup H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.RationalPoint2 K₀), S.Generates2 Z ∧ S.specialisations Z = H₀

def isNormalizedIntegral (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.RationalPoint2 S.E) : Prop := ∃ x, p.Has2 x ∧ S.isNormalizedIntegral O x

def reducesTo2 (O : ValuationSubring S.E) (p q : S.G.RationalPoint2 S.E) : Prop :=
  ∃ x y, p.Has2 x ∧ q.Has2 y ∧ S.isNormalizedIntegral O x ∧ ∀ l, O.valuation (x l - y l) < 1

def IntegralGroupLaw (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.RationalPoint2 S.E) x y, p.Has2 x → q.Has2 y → S.isNormalizedIntegral O x → S.isNormalizedIntegral O y →
      ∃ j, S.isNormalizedIntegral O fun l => aeval (Sum.elim x y) (S.G.law j l)

end ProductCompatibility
end ArithmeticResults.LogCotangent2
