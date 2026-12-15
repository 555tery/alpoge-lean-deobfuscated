/- Reading edition
Defines conditions on derivation images, constant fields and dense specialisations,
together with implications connecting them to specialisation closure and arithmetic height
bounds.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def PreservesFormImage (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def ImageSpannedOverBase (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def HasDenseSpecialisations {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def EffectiveEstimatesToHeightBound : Prop :=
  ∀ G G' : ℕ → ℕ, ArithmeticCore.V.Vojta.IteratedLift 4 G G' →
      ArithmeticCore.V.Vojta.HoldsAbove G ArithmeticCore.V.Vojta.Size2.BoxEstimates →
    ArithmeticCore.V.Vojta.Field.JacobianStatement → ArithmeticCore.V.Vojta.TangentMinorHeightBound G
        (ArithmeticCore.V.Vojta.growthValue G) →
    UniformHeightConductorBound G' (ArithmeticCore.V.Vojta.growthValue G')

def SpecialisationsClosedUnderSubAdd : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.RationalPoint2 K), ω.InChart2 o ξ → P.Has2 ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ImageSpannedOverBase (fun (D : Derivation E K K) a => ω.value2 a o ξ D) (fun _ => True) →
    ∀ p q s : G.RationalPoint2 E, P.Specialises2 E p → P.Specialises2 E q → P.Specialises2 E s → P.Specialises2 E (p - q + s)

def SpecialisationClosureToGroupBound : Prop := SpecialisationsClosedUnderSubAdd → ∀ A B,
    UniformHeightConductorBound A B → UniformCosetOrHeightBound A B

def GroupHeightBoundReduction : Prop := ∀ A B, UniformCosetOrHeightBound A B → CosetOrHeightBound

def ExactFormCombinationVanishes : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.value2 a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def StableDerivationsAndConstants : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ ω : importedLogForms ρ, ω.Spanning2 → ω.Closed2 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.value2 a o ξ D
    ImageSpannedOverBase w (PreservesFormImage w) ∧ ∃ C : IntermediateField E K,
      (∀ D, PreservesFormImage w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, PreservesFormImage w D → D f = 0) → f ∈ C

def ExactFormsToStableDerivations : Prop := ExactFormCombinationVanishes → StableDerivationsAndConstants

def FormCombinationDescent : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Closed2 →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.InChart2 o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value2 a o' y D') = n • ∑ a, lam i a • ω.value2 a o ξ D

def NoDenseRigidSpecialisations : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ ω : importedLogForms ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.InChart2 o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value2 a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, PreservesFormImage w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ HasDenseSpecialisations F y

def NoNumberFieldSpecialisation : Prop := StatementData.UnboundedSpecializationConductor → NoDenseRigidSpecialisations

def DenseSpecialisationsGiveBaseSpan : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
  ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.InChart2 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → HasDenseSpecialisations F ξ →
    ImageSpannedOverBase (fun (D : Derivation E K K) a => ω.value2 a o ξ D) fun _ => True

def DeriveBaseSpanFromDescent : Prop := StableDerivationsAndConstants → FormCombinationDescent →
    NoDenseRigidSpecialisations → DenseSpecialisationsGiveBaseSpan

def BaseSpanAndClosureReduction : Prop := DenseSpecialisationsGiveBaseSpan → SpecialisationsClosedUnderSubAdd →
    OrdinaryFiniteCosetDecomposition

end ArithmeticResults.LogCotangent2
