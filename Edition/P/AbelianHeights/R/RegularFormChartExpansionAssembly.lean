/- Reading edition
Assembles analytic, Jacobian, algebraic evaluation and chart membership inputs about theta
functions to show a regular top form expands as a chart-algebra combination of wedges of
theta ratio differentials.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module MvPolynomial MeasureTheory

def thetaDifferentiable : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ c : ThetaCharacteristic g M, Differentiable ℂ fun z => thetaSeries M τ z c

def thetaRatioJacobianNonzero : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (b : ThetaCharacteristic g M) (z : Fin g → ℂ),
      thetaSeries M τ z b ≠ 0 → ∃ I : Fin g → ThetaCharacteristic g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
                (Pi.single k 1)).det ≠ 0

def algebraicPointEvaluation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((k : thetaFunctionField hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, thetaSeries M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaSeries M τ z c / thetaSeries M τ z b

def holomorphicMemChart : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (r : thetaFunctionField hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | thetaSeries M τ z b ≠ 0} ∧
              ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) → r ∈ chartRing hM ρ b

def kaehlerWedgeJacobian : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ →
      ∀ (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (r : Fin g → thetaFunctionField hM ρ),
        ∃ J : thetaFunctionField hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.formIn2 L (thetaFunctionField hM ρ) ∧
          ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((J : thetaFunctionField hM ρ)) : F) z * modelJacobianFunction hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : thetaFunctionField hM ρ)) : F)) z (Pi.single k 1)).det

def regularModelJacobianConstant : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, modelJacobianFunction hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def chartWedgeJacobian : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : ThetaCharacteristic g M) (I : Fin g → ThetaCharacteristic g M),
            ∃ J ∈ chartRing hM ρ b, chartDifferentialWedge hM ρ b I = J • m.formIn2 L (thetaFunctionField hM ρ) ∧
              ∀ᵐ z, c * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((J : thetaFunctionField hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => thetaSeries M τ z (I j) / thetaSeries M τ z b) z
                (Pi.single k 1)).det

def chartWedge_of_inputs : Prop :=
  thetaDifferentiable → kaehlerWedgeJacobian → regularModelJacobianConstant → holomorphicMemChart →
    chartWedgeJacobian

def chartWedgesGenerateUnit : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          ∀ b : ThetaCharacteristic g M, ∃ (n : ℕ) (a J : Fin n → thetaFunctionField hM ρ)
            (I : Fin n → Fin g → ThetaCharacteristic g M),
            (∀ k, a k ∈ chartRing hM ρ b ∧ J k ∈ chartRing hM ρ b ∧
              chartDifferentialWedge hM ρ b (I k) = J k • m.formIn2 L (thetaFunctionField hM ρ)) ∧
            ∑ k, a k * J k = 1

def wedgesUnit_of_inputs : Prop :=
  thetaDifferentiable → thetaRatioJacobianNonzero → algebraicPointEvaluation → chartWedgeJacobian → chartWedgesGenerateUnit

def regularForm_of_wedgesUnit : Prop := chartWedgesGenerateUnit → regularFormChartExpansion

theorem regular_form_expansion_of_inputs (analyticInput : thetaDifferentiable) (baseInput10 : thetaRatioJacobianNonzero)
    (pointBounds4 : algebraicPointEvaluation) (expansionInput : holomorphicMemChart) (chartInput3 : kaehlerWedgeJacobian)
    (closureInput : regularModelJacobianConstant) (assembleStep : chartWedge_of_inputs) (hUnitAux3 : wedgesUnit_of_inputs)
    (finish2 : regularForm_of_wedgesUnit) : regularFormChartExpansion :=
  finish2 (hUnitAux3 analyticInput baseInput10 pointBounds4 (assembleStep analyticInput chartInput3 closureInput expansionInput))

def ThetaSeriesAnalyticity : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ c : ThetaCharacteristic g M, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ

def analyticZeroSetNull : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def nonIdealPolyAeNonzero : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), sourceSiegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (ThetaCharacteristic g M) L),
      Q ∉ thetaRelationIdeal L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q ≠ 0

def aeNonzero_of_analytic : Prop := ThetaSeriesAnalyticity → analyticZeroSetNull → nonIdealPolyAeNonzero

def wedgeJacobian_of_analytic : Prop := ThetaSeriesAnalyticity → nonIdealPolyAeNonzero → kaehlerWedgeJacobian

def idealZerosAreThetaPoints : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ p : ThetaCharacteristic g M → ℂ, p ≠ 0 →
      (∀ P ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * thetaSeries M τ z c

def aeRelationsAlgebraic : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : thetaFunctionField hM ρ)) : F) z = 0) →
          ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def pointEval_of_inputs : Prop :=
  thetaFunctionNonvanishing → ThetaSeriesAnalyticity → nonIdealPolyAeNonzero → idealZerosAreThetaPoints →
    aeRelationsAlgebraic → algebraicPointEvaluation

def locallyAnalyticQuotient : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (φ : chartRing hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((k : thetaFunctionField hM ρ)) : F) z = φ k) →
            thetaSeries M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaSeries M τ z₀ c / thetaSeries M τ z₀ b) →
            ∀ r : thetaFunctionField hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) →
            ∃ s t : chartRing hM ρ b, φ t ≠ 0 ∧ r * t = s

def analyticMemChart : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ →
          ∀ (b : ThetaCharacteristic g M) (r : thetaFunctionField hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | thetaSeries M τ z b ≠ 0} ∧
              ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) → r ∈ chartRing hM ρ b

def analyticMemChart_of_inputs : Prop :=
  ThetaSeriesAnalyticity → analyticZeroSetNull → nonIdealPolyAeNonzero → algebraicPointEvaluation →
    locallyAnalyticQuotient → analyticMemChart

def chartWedge_of_analytic : Prop :=
  ThetaSeriesAnalyticity → nonIdealPolyAeNonzero → kaehlerWedgeJacobian → regularModelJacobianConstant →
    analyticMemChart → chartWedgeJacobian

def wedgesUnit_of_analytic : Prop :=
  ThetaSeriesAnalyticity → nonIdealPolyAeNonzero → thetaRatioJacobianNonzero → algebraicPointEvaluation → chartWedgeJacobian →
    chartWedgesGenerateUnit

theorem regular_form_chart_expansion2 (indepAux : thetaFunctionNonvanishing) (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    (baseInput10 : thetaRatioJacobianNonzero) (indepInput : idealZerosAreThetaPoints) (sumExpansion : aeRelationsAlgebraic)
    (hPrior : locallyAnalyticQuotient) (closureInput : regularModelJacobianConstant)
    (hIndepAux12 : aeNonzero_of_analytic) (hModelInput2 : wedgeJacobian_of_analytic) (hPointBoundsOfIndep : pointEval_of_inputs)
    (hInitialData : analyticMemChart_of_inputs) (assembleStep : chartWedge_of_analytic)
    (hUnitAux3 : wedgesUnit_of_analytic) (finish2 : regularForm_of_wedgesUnit) : regularFormChartExpansion := by
  have hAnalyticAux := hIndepAux12 hAn hNull
  have pointBounds4 := hPointBoundsOfIndep indepAux hAn hAnalyticAux indepInput sumExpansion
  exact finish2 (hUnitAux3 hAn hAnalyticAux baseInput10 pointBounds4 (assembleStep hAn hAnalyticAux (hModelInput2 hAn hAnalyticAux) closureInput (hInitialData hAn hNull hAnalyticAux pointBounds4 hPrior)))

end ArithmeticCore.AbelianHeights2
