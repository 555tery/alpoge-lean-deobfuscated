/- Reading edition
Defines polynomial shifts and a reflected coefficient operator on Witt coordinates, then
assembles weight, linearity, evaluation and relation hypotheses into a reduction result.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

structure PolynomialShiftData (ι κ : Type) [Fintype ι] [Fintype κ] (c N : ℕ) where
  ρ : κ → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  η : ι → MvPolynomial (ι ⊕ Option κ) ℤ
  hRhoDegree2 : ∀ i, (ρ i).totalDegree ≤ c
  hDeltaDegree2 : Δ.totalDegree ≤ c
  support : ∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
    ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))
  hRhoCongr : ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
    Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
      Ideal.span {X (.inr none) * rename .inl Δ - 1}

namespace PolynomialShiftData
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : PolynomialShiftData ι κ c p) (K : Type) [Field K]

def shift : JetCoeffIndex K 2 ι →ₐ[K] JetCoeffIndex K 2 (ι ⊕ Option κ) := ev K _ fun l =>
  wittVariables p (fun _ : ι ⊕ Option κ => 2) K (.inl l) + WittVector.teichmuller p ((wittEvalPoly p K (S.η l)).coeff 0)

def seriesSubstitution : CoordinateFamily p (ι ⊕ Option κ) (Polynomial (Polynomial (JetCoeffIndex K 2 ι)))
  | .inl l => WittVector.map (Polynomial.C.comp Polynomial.C) (wittVariables p (fun _ : ι => 2) K l)
  | .inr none => WittVector.teichmuller p (Polynomial.C Polynomial.X)
  | .inr (some i) => WittVector.teichmuller p
      (Polynomial.X * Polynomial.C (Polynomial.C ((wittEvalPoly p K (S.ρ i)).coeff 0)))

def clearedShiftSum (A : JetCoeffIndex K 2 ι) : JetCoeffIndex K 2 ι :=
  ∑ j ∈ Finset.range p, Polynomial.eval ((wittEvalPoly p K S.Δ).coeff 0)
    (Polynomial.reflect (2 * p) ((ev K _ (S.seriesSubstitution K) (S.shift K A)).coeff j))

def shiftRelationIdeal : Ideal (JetCoeffIndex K 2 (ι ⊕ Option κ)) :=
  Ideal.span (Set.range fun i : κ => (wittEvalPoly p K (X (.inr (some i)))).coeff 0) ^ p ⊔
    Ideal.span {(wittEvalPoly p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0}
end PolynomialShiftData

def ForAllSeriesData (P : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (_ : PolynomialShiftData ι κ c p) (K : Type)
    [Field K], Prop) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (c p : ℕ) [Fact p.Prime] (S : PolynomialShiftData ι κ c p)
  (K : Type) [Field K] [CharP K p], P ι κ c p S K

def ShiftWeightBound : Prop := ForAllSeriesData fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ s γ : ℝ), 0 ≤ t₀ → 0 ≤ s →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weightAtMost p _ K τ γ,
    S.shift K A ∈ weightAtMost p _ K (Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)) γ

def ReflectionWeightBound : Prop := ForAllSeriesData fun ι _ _ _ c p _ S K _ => ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weightAtMost p _ K τ γ, S.clearedShiftSum K A ∈ weightAtMost p _ K τ (γ + 4 * c * t₀)

def ReflectionLinearity : Prop := ForAllSeriesData fun _ _ _ _ _ p _ S K _ => IsLinearMap K (S.clearedShiftSum K) ∧
  ∀ h A, S.clearedShiftSum K (wittEvalZeroPow p K h * A) = wittEvalZeroPow p K h * S.clearedShiftSum K A

def ReflectionEvaluation : Prop := ForAllSeriesData fun ι _ _ _ _ p _ S K _ => ∀ x : CoordinateFamily p ι K,
  isNondegenerateWittPoint (Set.range S.ρ) S.Δ x → ∀ A,
    ev K _ x (S.clearedShiftSum K A) = (aeval x S.Δ).coeff 0 ^ (2 * p) * ev K _ x A

def ShiftRelationCongruence : Prop := ForAllSeriesData fun ι κ _ _ _ p _ S K _ => ∀ i, ∀ j < 2,
  S.shift K ((wittEvalPoly p K (S.ρ i)).coeff j) - (wittEvalPoly (ι := ι ⊕ Option κ) p K (rename .inl (S.ρ i)) +
    WittVector.teichmuller p (-(wittEvalPoly (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0)).coeff j ∈
      S.shiftRelationIdeal K

def ReflectionReductionBound : Prop := ForAllSeriesData fun _ _ _ _ c p _ S K _ => p ≠ 2 → (wittEvalPoly p K S.Δ).coeff 0 ≠ 0 →
  ∀ b, ∀ A ∈ relationIdealSpan p K S.ρ b, S.clearedShiftSum K A ∈ weightedRelationSpace2 p K S.ρ (b + (9 * c + 2))

def ReflectionWeightFromShift : Prop := wittEvalProperties → ShiftWeightBound → ReflectionWeightBound
def ReflectionEvaluationFromShift : Prop := wittEvalProperties → ShiftWeightBound → ReflectionEvaluation
def ReductionFromReflectionProperties : Prop := wittEvalProperties → ShiftWeightBound → ShiftRelationCongruence → ReflectionLinearity → ReflectionWeightBound →
  ReflectionReductionBound

theorem reduction_of_series_properties (weight : ShiftWeightBound) (placeEmbedding : ReflectionLinearity) (relations : ShiftRelationCongruence)
    (degree : ReflectionWeightFromShift) (value : ReflectionEvaluationFromShift) (mapColumn : ReductionFromReflectionProperties) : operatorFromEval := by
  intro facts ι κ _ _ ρ Δ c hs h₁ h₂ p _ K _ _ hp h₀
  obtain ⟨η, h₃, h₄⟩ := hs p
  let S : PolynomialShiftData ι κ c p := ⟨ρ, Δ, η, h₁, h₂, h₃, h₄⟩
  refine ⟨(placeEmbedding ι κ c p S K).1.mk' _, fun τ t₀ γ ht hτ A hA => ?_, (placeEmbedding ι κ c p S K).2,
    value facts weight ι κ c p S K, mapColumn facts weight relations placeEmbedding (degree facts weight) ι κ c p S K hp h₀⟩
  refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (degree facts weight ι κ c p S K τ t₀ γ ht hτ A hA) a ha).trans ?_
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) ht]

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
