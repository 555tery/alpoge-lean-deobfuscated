/- Reading edition
States a conductor-type bound for relative heights, field extension and model construction
from period matrices, base-change behaviour of local and total heights, and discriminant
bounds for mostly unramified extensions.
-/

module
public import P.AbelianHeights.A.AbelianVarietyPeriodsAndTorsion
public import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module MvPolynomial

def relHeightConductorBound : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K),
      finrank ℚ K = d → A.dim = g → A.hasSiegelPeriodMatrix →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt2 w) →
      ∀ m : ImportedTopFormModel K A.functionField2 g, m.Regular2 →
        m.relFaltingsHeight2 ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def levelStructureFieldBound : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → sourceSiegel Ω → A.hasPeriodMatrix σ Ω →
      (∀ w ∉ S, A.HasGoodReductionAt2 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : ThetaCharacteristic A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        isScaledEmbedding i (thetaConstant M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.torsionDefinedOver (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def thetaModelOfPeriodMatrix : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), sourceSiegel Ω → A.hasPeriodMatrix σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : ThetaCharacteristic A.dim M → L), i.comp (algebraMap K L) = σ →
      isScaledEmbedding i (thetaConstant M Ω) y → A.torsionDefinedOver (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (ThetaCharacteristic A.dim M) L →ₐ[L] F)
      (φ : A.functionField2 →+* thetaFunctionField hM ρ), isThetaRealization L i Ω M F ρ ∧
      IsCompositum2 (algebraMap K L) (algebraMap K A.functionField2)
        (algebraMap L (thetaFunctionField hM ρ)) φ

def baseChangeModel : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : ImportedTopFormModel K E g, ∃ m' : ImportedTopFormModel L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))

def sumEmbeddingsBaseChange : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def finLogNormSumBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.finLogNormSum2 ≤ ((finrank K L : ℝ) : EReal) * m.finLogNormSum2

def finLogNormBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g), m.Regular2 → m'.Regular2 →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.finLogNorm2 w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.finLogNorm2 w

def localSumBaseChange : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def finSumBaseChangeOfLocal : Prop :=
  finLogNormBaseChange → localSumBaseChange → finLogNormSumBaseChange

def integralElementsConstant : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (x : A.functionField2), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.functionField2)

def relHeightBaseChange : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : ImportedTopFormModel K E g, m.Regular2 → ∃ m' : ImportedTopFormModel L E' g, m'.Regular2 ∧
      ((finrank K L : ℝ) : EReal) * m.relFaltingsHeight2 ≤ m'.relFaltingsHeight2

def relHeightBaseChangeOfParts : Prop :=
  baseChangeModel → sumEmbeddingsBaseChange → finLogNormSumBaseChange → relHeightBaseChange

def discrBoundUnramified : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def discrBoundOfNormalized : Prop := rootDiscriminantBound → discrBoundUnramified

end ArithmeticCore.AbelianHeights2
