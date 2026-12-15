/- Reading edition
Defines the approximation, weighted sum, validity, product satisfaction and arithmetic
admissibility conditions used to connect discrete rule systems with polynomial evaluation.
-/

import P.ExplicitBounds.D.DiscreteRuleSystemConstruction
import P.ExplicitBounds.L.LiftedPointValuesAndExponents

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open ArithmeticCore.E

variable [Size2]

def FiltrationTransfer : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Size2.exists_bounded_coeffs_det_ne_zero d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Size2.exists_bounded_coeffs_det_ne_zero d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

def RelationMonomialConstraint : Prop := PrimeDefectBounds.TranslatedWeightCongruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) →
        PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    PrimeDefectBounds.TupleCongruent p n y' (PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : WittMultiIndex
        (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
            (PrimeDefectBounds.defectDepth ι κ φ n s)) (weightBound : ℝ),
      3 * PrimeDefectBounds.baseMargin k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 weightBound →
          k * indexWeight p 1 B + weightBound < N →
      PrimeDefectBounds.SatisfiesConstraint p N y' (gridConstraint κ n i ⊓ PrimeDefectBounds.relationConstraint κ n)
          (PrimeDefectBounds.embedBase
          (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (wittVariables p (fun _ : ι => n)
            (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def LiftPowerConstraint : Prop := PrimeDefectBounds.TranslatedWeightCongruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) →
        PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    PrimeDefectBounds.TupleCongruent p n y' (PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (PrimeDefectBounds.defectDepth ι κ φ n s))
        (weightBound : ℝ),
      0 ≤ gg → (gg + 3 * PrimeDefectBounds.baseMargin k s) * N < E → A ∈ weightAtMost p _ _ 1 weightBound → k * (E : ℝ) + weightBound <
          N →
      PrimeDefectBounds.SatisfiesConstraint p N y' (gridConstraint κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + PrimeDefectBounds.baseMargin k s)))
        (PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (wittFrobeniusSubstitution p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def TaylorRemainderConstraint : Prop := PrimeDefectBounds.TranslatedWeightCongruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ),
    PrimeDefectBounds.TupleCongruent p n y' (PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
        n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (PrimeDefectBounds.defectDepth ι κ φ n s)) (otherWeight weightBound : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 otherWeight → A ∈ weightAtMost p _ _ 1 weightBound → otherWeight + weightBound < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * PrimeDefectBounds.baseMargin k s * N ∧
          PrimeDefectBounds.embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p)
                (fun _ : ι => n) (PrimeDefectBounds.stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weightAtMost p _ _ 1 otherWeight ∧
          ∀ i' : Fin s, i' < i → PrimeDefectBounds.embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p)
              J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p)
                (fun _ : ι => n) (PrimeDefectBounds.stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (PrimeDefectBounds.stageSlots κ i')) (2 * PrimeDefectBounds.baseMargin k s * N)) ∧
        PrimeDefectBounds.SatisfiesConstraint p N y' (gridConstraint κ n i) (PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, PrimeDefectBounds.embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p)
                (fun _ : ι => n) (PrimeDefectBounds.stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def tupleApproximates (x : ParameterTuple ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + PrimeDefectBounds.errorScale k / k ≤ tupleWeight2 x l ∧ (tupleWeight2 x l : ℝ) ≤ τ l +
      PrimeDefectBounds.errorScale k / k + 3 / Size2.sz k) ∧
  (∀ i : Fin s, γ i + 2 * PrimeDefectBounds.errorScale k ≤ tupleGamma x i)

open Classical in
def tupleSumBounds (x : ParameterTuple ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, PrimeDefectBounds.stageWeightThreshold k s (i + 1) (tupleGamma x i) + PrimeDefectBounds.stageScale k s (i + 1) *
      PrimeDefectBounds.errorScale k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * PrimeDefectBounds.weightGain k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * PrimeDefectBounds.weightGain k s (i + 1) (x.2.2.1 i f) ≤ PrimeDefectBounds.stageScale k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def discreteRuleSystemValidity : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      SizeConditions ι κ φ n s k →
  k < Size2.sz k ∧ ∀ x : ParameterTuple ι φ s k, (tupleRuleSystem ι κ φ n s k x).WellFormed

def parameterTupleExistence : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (weight4 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ weight4 j f ∧ weight4 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * weight4 j f) →
    ∃ x : ParameterTuple ι φ s k, tupleApproximates x g τ γ ∧ tupleSumBounds x (fun i f => weight4 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Size2.sz k : ℝ) ≤ weight4 i f)

def stageProductSatisfaction : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      SizeConditions ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ParameterTuple ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ),
    tupleApproximates x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size2.sz k < p → (Size2.sz k : ℝ) ≤ N → N ^ 3 ≤ p → PrimeDefectBounds.TupleCongruent p n y'
        (PrimeDefectBounds.evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (PrimeDefectBounds.stageExponent2 k s (i + 1) N) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ PrimeDefectBounds.nullStage p n k
          (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (PrimeDefectBounds.defectDepth ι κ φ n s),
          R ∈ weightAtMost p _ _ (indicatorWeight2
          (PrimeDefectBounds.stageSlots κ i)) (PrimeDefectBounds.stageMargin k s
          (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (PrimeDefectBounds.tailBudget k s (i + 1) * N) →
        ∃ h : (∏ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p
            (PrimeDefectBounds.defectDepth ι κ φ n s)
            (PrimeCoordinates.PrimeFieldClosure p) N,
          (⟨_, h⟩ : truncatedSpace p (PrimeDefectBounds.defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) ∈
              expressionSubmodule p
              (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
              (stageExpression κ n x i)

def renamedProductWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : ParameterTuple ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    tupleApproximates x g τ γ → (Size2.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m →
        CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ PrimeDefectBounds.stageScale k s (i + 1) * N → (∀ a, P a ∈ weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ i)) →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (PrimeDefectBounds.defectDepth ι κ φ n s),
        R ∈ weightAtMost p _ _ (indicatorWeight2
        (PrimeDefectBounds.stageSlots κ i)) (PrimeDefectBounds.stageMargin k s
        (i + 1) * N) →
      (∏ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightBelow p (PrimeDefectBounds.defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
                (fun l => (stageWeight2 κ x i l : ℝ)) (PrimeDefectBounds.stageWeightThreshold k s
                (i + 1) (tupleGamma x i) * N)

def stageProductSatisfactionReduction : Prop := PrimeDefectBounds.TranslatedWeightCongruence → renamedProductWeightBound →
    PrimeDefectBounds.EmbeddedWeightBounds → RelationMonomialConstraint →
    LiftPowerConstraint → TaylorRemainderConstraint → stageProductSatisfaction

def tupleSystemWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : ParameterTuple ι φ s k), 1 ≤ k →
  ∀ l, (tupleRuleSystem ι κ φ n s k x).τ l ≤ 1

def tupleDataAdmissibility : Prop := PrimeDefectBounds.PolynomialEvaluationHeightBound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      SizeConditions ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : ParameterTuple ι φ s k),
    (((Q + 1) * Size2.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size2.sz k : ℕ) : ℝ) * (integerLogHeight
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, PolynomialBound k ((Q + 1) * Size2.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        tupleApproximates x g τ γ →
    AdmissibleCoordinates (tupleRuleSystem ι κ φ n s k x) Q J q (PointLifting.liftedPointValues (s := s) (k := k) n y w
        ρ pl) (PointLifting.liftedPointExponents (s := s) (k :=
        k) n e pl)

end ArithBounds.DiscreteRules
