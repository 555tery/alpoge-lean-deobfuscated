/- Reading edition
Defines local unique factorization and denominator nonvanishing conditions for chart
subalgebras of theta function fields at complex points, and states their implication for
suitable levels.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField MeasureTheory

def chartLocalUfd (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def chartDenominatorNonvanishing (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : thetaFunctionField hM ρ) : F) z = φ k) →
            thetaSeries M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaSeries M τ z₀ c / thetaSeries M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : chartRing hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (chartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (chartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : thetaFunctionField hM ρ) / (t : thetaFunctionField hM ρ) :
                      thetaFunctionField hM ρ) : F) z = H z) →
              φ t ≠ 0

def chartConditionsImplication : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    chartLocalUfd g M hM ∧ chartDenominatorNonvanishing g M hM) → locallyAnalyticQuotient

end ArithmeticCore.AbelianHeights2
