/- Reading edition
Defines coefficient variations induced by moving roots and organizes elimination,
interpolation, derivative bounds and integrality estimates used to establish minimal
polynomial rigidity.
-/

import P.Vojta.M.MinimalPolynomialCoefficientRigidity
import P.Vojta.G.GrowthIterationAndJumpClosurePart2
import P.ExplicitBounds.L.LocalExpansionAndDiscriminantConditions

section

noncomputable section
namespace ArithmeticCore.V.ArithmeticRigidity.Interpolation
open NumberField MvPolynomial TrivSqZeroExt ArithmeticCore.V.Vojta
open Fintype (card)

def constraintCoeffs {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff i

def coefficientVariation {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff i

def dualValuation {ι A : Type} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A := inl (y i) + inr (v i)

structure ShiftChainCondition {F : Type} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ), s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) →
    θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

def ShiftChainConditions : Prop := ∀ B : ℕ, 0 < B → ShiftChainCondition (NormedField.toAbsoluteValue ℂ) B (1 / B) ∧
  ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ), IsNonarchimedean w → ShiftChainCondition w B (w B.factorial)

def SingleRootProductElimination : Prop := ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ), Bounded2 g H →
  ∃ R : MvPolynomial τ ℤ, Bounded2 ((2 * (d + g) + 1) ^ 2) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = constraintCoeffs z → aeval y R = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H

def DualNumberEvaluationIdentities : Prop := ∀ (A : Type) [CommRing A],
  (∀ (ι : Type) [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ),
    aeval (dualValuation y v) f = inl (aeval y f) + inr (segmentPoint y v f)) ∧
  ∀ (d : ℕ) (z β : Fin d → A), constraintCoeffs (dualValuation z β) = dualValuation (constraintCoeffs z) (coefficientVariation z β)

def DualNumberProductEstimate : Prop := ∀ (F S σ : Type) [Field F] [Fintype S] [DecidableEq S] [Fintype σ] (w : AbsoluteValue F ℝ)
  (B : ℕ) (θ Λ : ℝ) (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S), ShiftChainCondition w B θ → card σ ^ card S ≤ B → 0 ≤ Λ →
  (∀ s, 0 ≤ M s) → (∀ α, w ((∏ s, ∑ p, C (dualValuation (a s) (b s) p) * X p).coeff α).snd ≤
    Λ * w ((∏ s, ∑ p, C (dualValuation (a s) (b s) p) * X p).coeff α).fst) →
  (∀ s p, w (a s p * T p) ≤ M s) → ∑ p, a s₀ p * T p = 0 →
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤ Λ * ∏ s, M s

def ShiftChainSeparation : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (B d : ℕ) (θ : ℝ) (z : Fin d → F)
  (s : Fin d → Fin d), ShiftChainCondition w B θ → d.factorial + 2 ≤ B → Function.Injective z → s ≠ id →
    ∃ a b, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b)))

def SimultaneousLinearFormLowerBound : Prop := ∀ (F S P : Type) [Field F] [Fintype S] [Fintype P] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ)
  (c : S → P → F), ShiftChainCondition w B θ → card S + 2 ≤ B →
    ∃ t : P → ℕ, (∀ p, t p ≤ card S ^ 2) ∧ ∀ s p, θ ^ (3 * card S) * w (c s p) ≤ w (∑ r, t r * c s r)

def weightLowerBound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (d : ℕ) (q : ℝ) (z β : Fin d → F),
  IsNonarchimedean w → 1 < q → (∀ n : ℕ, 0 < n → n ≤ d → w n = 1) → (∀ a, w (z a) ≤ 1) →
  (∀ i, w (coefficientVariation z β i) ≤ 1) → (∀ a b, w (β a - β b) ≤ q * w (z a - z b)) → ∀ a, w (β a) < q

def RootVariationInterpolation : Prop := ∀ (d : ℕ) (P : Polynomial ℚ) (v : Fin d → ℚ), P.Separable → ∃ R : Polynomial ℚ,
  ∀ (F : Type) [Field F] [CharZero F] (z : Fin d → F),
    P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
      (coefficientVariation z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F)

def MinimalPolynomialSplitting : Prop := ∀ (x : ℂ) (d : ℕ), IsIntegral ℚ x → (minpoly ℚ x).natDegree = d →
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F), Function.Injective z ∧
    (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a))

variable (G : ℕ → ℕ)

def RootTupleProductElimination : Prop := ∀ (g d k : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ), d + k ≤ g →
  Bounded2 g H → ∃ R : MvPolynomial τ ℤ, Bounded2 (G g) R ∧ ∀ (A : Type) [CommRing A] (z : Fin d → A) (y : τ → A),
    y ∘ u = constraintCoeffs z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H

def LinearFormProductCoefficientBound : Prop := ∀ (g d : ℕ) (σ : Type) [Fintype σ] (x : σ → MvPolynomial (Fin d) ℤ), d + card σ ≤ g →
  (∀ p, Bounded2 g (x p)) → ∃ f : (σ →₀ ℕ) → MvPolynomial (Fin d) ℤ, (∀ α, Bounded2 (G g) (f α)) ∧
    ∀ (A : Type) [CommRing A] (z : Fin d → A) (α : σ →₀ ℕ),
      aeval (constraintCoeffs z) (f α) = (∏ s : Fin d → Fin d, ∑ p, C (aeval (z ∘ s) (x p)) * X p).coeff α

def RootDirectionalDerivativeBound : Prop := ∀ (g d : ℕ) (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F)
  (x : MvPolynomial (Fin d) ℤ) (r : F), d ≤ g → Bounded2 g x → ShiftChainCondition w (G g) θ → Function.Injective z → 0 ≤ Λ →
  (∀ f, Bounded2 (G g) f → w (segmentPoint (constraintCoeffs z) (coefficientVariation z β) f) ≤ Λ * w (aeval (constraintCoeffs z) f)) →
    w (r * aeval z x) ≤ 1 → θ ^ G g * w (r * segmentPoint z β x) ≤ Λ

def ScaledRootVariationIntegrality : Prop := ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d), d ≤ g → Function.Injective z → (∀ b, IsIntegral ℤ (z b)) →
  ArithBounds.FieldCounting.radicalIntegral m (τ (z a)) → (constraintCoeffs z = fun i => (e i : F)) →
  ((coefficientVariation z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ f, Bounded2 (G g) f → PadicDirectionalDerivativeBound (m * (G g).factorial) e v f) →
    IsIntegral ℤ (((G g).factorial : F) * Polynomial.aeval (z a) R)

def genericRootBound : Prop := PolynomialBoundProperties → SingleRootProductElimination
def RootProductElimination : Prop := PolynomialBoundProperties → SingleRootProductElimination → ∀ G G',
    IteratedLift 1 G G' → RootTupleProductElimination G'
def linearFormBound : Prop := PolynomialBoundProperties → ∀ G G', Lift G G' → RootTupleProductElimination G →
    LinearFormProductCoefficientBound G'
def separationBound : Prop := PolynomialBoundProperties → DualNumberEvaluationIdentities → DualNumberProductEstimate →
    ShiftChainSeparation → SimultaneousLinearFormLowerBound → ∀ G G', Lift G G' →
  LinearFormProductCoefficientBound G → RootDirectionalDerivativeBound G'
def segmentValuationBound : Prop := PolynomialBoundProperties →
    ArithBounds.RationalHeights.Elimination3.FinitePlaceDiscriminantBounds →
    ArithBounds.FieldCounting.integralityTransfer → ShiftChainConditions → weightLowerBound →
  ∀ G G', Lift G G' → RootDirectionalDerivativeBound G → ScaledRootVariationIntegrality G'
def MinimalPolynomialGrowthRigidity : Prop := PolynomialBoundProperties → ShiftChainConditions →
    RootVariationInterpolation → MinimalPolynomialSplitting → ∀ G G', Lift G G' →
  RootDirectionalDerivativeBound G → ScaledRootVariationIntegrality G → MinimalPolynomialRigidity2 G'

structure AuxiliaryEstimates3 : Prop where
  pairModel_property : ShiftChainConditions
  roots : genericRootBound
  dual : DualNumberEvaluationIdentities
  product : DualNumberProductEstimate
  separation : ShiftChainSeparation
  vector : SimultaneousLinearFormLowerBound
  strict : weightLowerBound
  coefficientVariation : RootVariationInterpolation
  split : MinimalPolynomialSplitting
  maps : RootProductElimination
  growth3 : linearFormBound
  speed : separationBound
  integral : segmentValuationBound
  rootData2 : MinimalPolynomialGrowthRigidity

end ArithmeticCore.V.ArithmeticRigidity.Interpolation
