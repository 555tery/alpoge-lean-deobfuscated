/- Reading edition
Defines Witt polynomial families on models and atlases, and states existence, uniqueness,
scaling, degree, cross-frame agreement and nonvanishing properties that assemble into the
chart norm bound.
-/

module
public import P.AbelianHeights.A.AtlasModelsAndWittBoundStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

def ImportedModel.isWittPolynomialFamily {k : Type} [Field k] {𝒮 : ProductCompatibility k} {R : Type} [CommRing R]
    [Algebra k R] (M : ImportedModel 𝒮 R) (p : ℕ) (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.Red2 → R) (basePoint9 : 𝒮.Frame → Fin 𝒮.dim → M.dualNumberDatum.forms2)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.dualNumberDatum.forms2), IsPDerivation p M.dualNumberDatum.base 1 δ ∧
    (∀ f, M.dualNumberDatum.hasWittPair p (M.polynomialJacobianCoords f) δ (basePoint9 f) (ϖ f)) ∧
    ∀ l f, P l f = M.dualFormData.polynomial l.1 l.2 (basePoint9 f) (ϖ f)

def LiftingAtlas.isAtlasPolynomialFamily {k : Type} [Field k] {𝒮 : ProductCompatibility k} (𝒜 : LiftingAtlas 𝒮) (p : ℕ)
    (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.isWittPolynomialFamily p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).isWittPolynomialFamily p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def PDerivationFrameExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R)
    (δ : B → R), IsPDerivation p 𝒟.base ε δ → ∃ ϖ, 𝒟.FrobeniusFrameCondition p ε δ ϖ

theorem infinitesimal_forms_of_germ_delta (h : GermDeltaExistence) (h' : WittRelationsFromDelta) : PDerivationFrameExists := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', hDeltaPos⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' hDeltaPos

def ModelPolynomialExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : ProductCompatibility k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : ImportedModel 𝒮 R), ∃ P, M.isWittPolynomialFamily p P

def ModelPolynomialExistenceReduction : Prop := SmoothPDerivationLift → JacobianDeltaCorrection → PDerivationFrameExists → ModelPolynomialExistence

def ModelPolynomialUniqueness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : ImportedModel 𝒮 R)
    (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.FunctionDualIndex) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.isWittPolynomialFamily p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, IsPDerivation p M.dualNumberDatum.base 1 δ → M.dualNumberDatum.FrobeniusFrameCondition p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.dualFormData.formDeterminant (RingHom.id R)
          l.1 l.2 fun a => M.dualFormData.evalForm2 (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def ModelPolynomialUniquenessReduction : Prop :=
  JacobianDeltaCorrection → PDerivationFrameExists → DeterminantTransformationLaw → polyEqOfEvalEqInfinite → ModelPolynomialUniqueness

def SectionFamilyExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮), ∃ P, 𝒜.isAtlasPolynomialFamily p P

def SectionExistenceReduction : Prop := ModelPolynomialExistence → ModelPolynomialUniqueness → DeterminantTransformationLaw → SectionFamilyExists

def WeightedScalingIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.isAtlasPolynomialFamily p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.pick4 t).act3 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.lossWeight p • P l f

def WeightedScalingReduction : Prop := TwistedDeltaTransport → DeterminantTransformationLaw → ModelPolynomialUniqueness → WeightedScalingIdentity

def AtlasPolynomialProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.isAtlasPolynomialFamily p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.lossWeight p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def AtlasPolynomialPropertiesReduction : Prop :=
  DetDegreeBound → TorusEigenvectorGrading → TranslationInvarianceSpecializes → WeightedScalingIdentity → AtlasPolynomialProperties

def FrameCrossAgreement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.isAtlasPolynomialFamily p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.AdmissibleCondition x →
      IsPDerivation p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f' (P l f')

def FrameCrossAgreementReduction : Prop := SmoothPDerivationLift → frameChangeInvariance → FrameCrossAgreement

def GoodPointNonvanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.isAtlasPolynomialFamily p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular2 x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def GoodPointNonvanishingReduction : Prop := GenericMinorNonvanishing → GoodPointNonvanishing

def FiniteFamilyNonvanishingReduction : Prop := GenericLinearCombinationNonzero → NonvanishingSectionsExist → FiniteFamilyNonvanishing

theorem chart_norm_bound_of_properties (h₁ : SectionFamilyExists) (h₂ : AtlasPolynomialProperties) (h₃ : FrameCrossAgreement)
    (h₄ : GoodPointNonvanishing) : NonvanishingSectionsExist := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
