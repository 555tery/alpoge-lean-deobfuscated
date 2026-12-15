/- Reading edition
Defines integrality of top differential forms, smooth models with the Néron mapping
property, conductor sets of forms, and uniform height statements quantified eventually
over number field extensions.
-/

module
public import P.AbelianHeights.T.TopFormHeightOverThetaFields
public import P.AbelianHeights.A.AbelianVarietyPeriodsAndTorsion

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section Approximation3
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def RegularOn2 (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def IsSmoothPlace2 (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smoothMultipliers2 (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, IsSmoothPlace2 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    RegularOn2 L O (algebraMap L K c • ω)}
end Approximation3

variable {L : Type} [Field L]

structure ImportedSmoothModel (A : AbelianVariety2 L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  algInst2 : QuasiCompact hom
  generic2 : A.toOver.left ⟶ left
  isPullback : IsPullback generic2 A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace ImportedSmoothModel
variable {A : AbelianVariety2 L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : ImportedSmoothModel A R)

def IsNeron2 : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic2

def localSectionsAt (z : 𝒩.left) : Set A.functionField2 :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic2 ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic2 ⁻¹ᵁ U) (𝒩.generic2.app U s)}

def multiplierSet {g : ℕ} (ω : ⋀[A.functionField2]^g Ω[A.functionField2⁄L]) : Set L :=
  {c | ∀ z, RegularOn2 L (𝒩.localSectionsAt z) (algebraMap L A.functionField2 c • ω)}
end ImportedSmoothModel

def forallModelsOverNumberField (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety2 L),
    ImportedSmoothModel A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R), P L R A 𝒩

def MultipliersEqSmoothOfNeronOrProper : Prop := forallModelsOverNumberField fun L R _ _ _ A 𝒩 => 𝒩.IsNeron2 ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.functionField2 Ω[A.functionField2⁄L] = g → ∀ ω : ⋀[A.functionField2]^g Ω[A.functionField2⁄L],
    𝒩.multiplierSet ω = smoothMultipliers2 L R ω

variable [NumberField L]

def DegreeBelow2 {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : ImportedTopFormModel L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.archSqNorm2 s).toReal / 2) / finrank ℚ L) ≤ H

def Eventually2 (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    IsCompositum2 (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def uniformHeightStatement2 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety2 K),
    ImportedTopFormModel K A.functionField2 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
    A.hasSiegelPeriodMatrix → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) →
    ∀ m : ImportedTopFormModel K A.functionField2 A.dim, m.Regular2 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def conductorHeightBound (C : ℕ → ℕ → ℕ → ℕ) : Prop := uniformHeightStatement2 C fun K _ _ A m H =>
  Eventually2 K A.functionField2 fun L' K' _ _ _ _ _ =>
    DegreeBelow2 m (smoothMultipliers2 L' (𝓞 L') (m.formIn2 L' K')) H

def modelHeightBound (C : ℕ → ℕ → ℕ → ℕ) : Prop := uniformHeightStatement2 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : AbelianVariety2 L') [Algebra A.functionField2 A'.functionField2],
    IsCompositum2 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField2 A'.functionField2) →
      ∀ 𝒩 : ImportedSmoothModel A' (𝓞 L'), 𝒩.IsNeron2 ∨ IsProper 𝒩.hom →
        DegreeBelow2 m (𝒩.multiplierSet (m.formIn2 L' A'.functionField2)) H

end ArithmeticCore.AbelianHeights2.Neron2
