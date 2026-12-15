/- Reading edition
Defines bounded kernel, factor height, generator and inverse conditions together with
implications connecting them to effective models of regular points.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.E.EffectiveTangentAndPeriodHeightInputs
import P.ExplicitBounds.R.RegularSystemsAndExtensionReductions

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial NumberField _root_.StatementData ArithmeticCore.V.Vojta
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def BoundedPolynomialKernel : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded2 g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, Bounded2 (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def RegularSystemElimination : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded2 g (ρ i)) → Bounded2 g h → IsRegularSystemAt T
      (fun i => DifferentialSpecialization.RationalExtensions.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded2 (G g) P ∧ DifferentialSpecialization.RationalExtensions.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (DifferentialSpecialization.RationalExtensions.subst p h)) fun t => x t)
          (DifferentialSpecialization.RationalExtensions.subst p P) = 0

def NormalizedFactorHeightBound : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def IsBoundedParameterExtension {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def BoundedMonicGenerator : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, Bounded2 g (ρ i)) → IsRegularSystemAt (Finset.univ.map e)
      (fun i => DifferentialSpecialization.RationalExtensions.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      IsBoundedParameterExtension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded2 (G g) θ ∧ UnivariateCoefficientBound (G g) W ∧
          UnivariateCoefficientBound (G g) B ∧
      (∀ l, UnivariateCoefficientBound (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := evalParamsAndVars c'' x θ
      evalAtRoot c'' (x ∘ e) ϑ W = 0 ∧ ArithBounds.FrameSpecialization.IsMinimalAtRoot c'' (x ∘ e) ϑ W ∧
          evalAtRoot c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalAtRoot c'' (x ∘ e) ϑ B * x l = evalAtRoot c'' (x ∘ e) ϑ (A l)

def BoundedInverseAtRoot : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → UnivariateCoefficientBound g W → UnivariateCoefficientBound g b →
      evalAtRoot c t ϑ W = 0 →
  ArithBounds.FrameSpecialization.IsMinimalAtRoot c t ϑ W → evalAtRoot c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), Bounded2 (G g) q ∧
        UnivariateCoefficientBound (G g) b' ∧ evalParamsAndVars c t q ≠ 0 ∧ evalParamsAndVars c t q =
            evalAtRoot c t ϑ b' * evalAtRoot c t ϑ b

def EffectivePointModel : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded2 g (ρ i)) →
  IsRegularSystemAt (Finset.univ.map e) (fun i => DifferentialSpecialization.RationalExtensions.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ evalParamsAndVars c x (num f) ≠ 0 ∧ evalParamsAndVars c x
      (den f) ≠ 0) →
    hasSmallHeightRelation (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : Construction6.FrameSpecialization γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), IsBoundedParameterExtension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsStandard (G g) 𝓜 (ArithBounds.FrameSpecialization.integerRelationIdeal c') ∧ WittPerturbations.IsFrameSolution 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c') c'' → WittPerturbations.IsFrameSolution 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalParamsAndVars (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * evalParamsAndVars (c'' ∘ j) (v' ∘ co) (den f) = evalParamsAndVars (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, Bounded2 g h → evalParamsAndVars c x h = 0 → evalParamsAndVars (c'' ∘ j) (v' ∘ co) h = 0

def ParameterRelationFromKernel : Prop := ∀ a G G', ForwardStep a G G' → BoundedPolynomialKernel G → RegularSystemElimination a G'
def FactorHeightFromDerivativeBounds : Prop := ∀ a G G', ForwardStep a G G' → ArithmeticCore.V.Vojta.Derivative2.RootHeightBound G →
    ArithmeticCore.V.Vojta.QuotientHeightBound G →
    NormalizedFactorHeightBound a G'
def ForwardStepReduction : Prop := ∀ a G G', ForwardStep a G G' → ArithmeticCore.V.Vojta.QuotientHeightBound G →
    RegularSystemElimination a G →
    NormalizedFactorHeightBound a G → BoundedMonicGenerator a G'
def PointModelFromMonicGenerator : Prop := DifferentialSpecialization.RationalExtensions.RegularSystemLift →
    ArithBounds.FrameSpecialization.IndependentVariableSpecialization →
    ArithBounds.FrameSpecialization.RootRelationSpecialization → ∀ a G G',
  ForwardStep a G G' → ArithmeticCore.V.Vojta.QuotientHeightBound G → RegularSystemElimination a G → BoundedMonicGenerator a G →
      BoundedInverseAtRoot G →
      EffectivePointModel a G'

end ArithBounds.ProjectiveEstimates.OrderedLevels
