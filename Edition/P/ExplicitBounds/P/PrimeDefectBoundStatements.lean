/- Reading edition
Defines stage submodules, coordinate embeddings and congruence conditions, then formulates
weight, height and constraint satisfaction estimates for the enlarged Witt polynomial
ring.
-/

import P.ExplicitBounds.P.PrimeDefectConstraintConstruction

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def TranslatedWeightCongruence : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p
      (PrimeCoordinates.PrimeFieldClosure p) y) (indicatorWeight2 T) θ ≤
    translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p
        (PrimeCoordinates.PrimeFieldClosure p) y') (indicatorWeight2 T') θ

def FiltrationTransfer : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], ArithmeticCore.ConstantTuple2.dimensionDepthBound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : CoordPolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ ArithmeticCore.ConstantTuple2.dimensionDepthBound d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight2 T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def TupleCongruent (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def nullStage (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
        Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ ArithmeticCore.relationSpace p _ n k r ⊔ ArithmeticCore.null p _ n k r τ γ U j) * weightAtMost p
        _ _ 1 k

end

def PolynomialEvaluationHeightBound : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → ArithmeticCore.PolynomialBound k Q J F →
  ArithmeticCore.integerLogHeight (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def SatisfiesConstraint (y : PointBounds2 ι s (tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ)
    (w : LatticeExpression (ArithmeticCore.Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (tupleGridBound ι n s k))))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ truncatedSpace p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N,
      (⟨Q, h⟩ : truncatedSpace p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N) ∈
          ArithmeticCore.ConstantTuple2.expressionSubmodule p _ N y w

variable (n) in
def stageCoord (i : Fin s) (v : CoordIndex (fun _ : ι => n)) : CoordIndex (defectDepth ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def embedStage (i : Fin s) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
        n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (defectDepth ι κ φ n s) :=
  rename (stageCoord (κ := κ) (φ := φ) n i)

def defectVariables : CoordinateFamily p (PrimeDefects ι κ φ s) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (defectDepth ι κ φ n s)) :=
    wittVariables p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)

def stageDifference (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s)) :=
  fun l => defectVariables (κ := κ) (φ := φ) (n := n) p (.inl l) -
      defectVariables (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def RelationMonomialConstraint : Prop := TranslatedWeightCongruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds2 ι s (tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        TupleCongruent p n y' (evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : WittMultiIndex (fun _ : κ => n)) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (defectDepth ι κ φ n s))
        (weightBound : ℝ),
      3 * baseMargin k s * N < indexWeight p 1 B → A ∈ weightAtMost p _ _ 1 weightBound → k * indexWeight p 1 B + weightBound < N →
      SatisfiesConstraint p N y' (gridConstraint κ n i ⊓ relationConstraint κ n)
          (embedBase (κ := κ) (φ := φ) (s := s) p n
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
            (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def LiftPowerConstraint : Prop := TranslatedWeightCongruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds2 ι s (tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        TupleCongruent p n y' (evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (defectDepth ι κ φ n s)) (weightBound : ℝ),
      0 ≤ gg → (gg + 3 * baseMargin k s) * N < E → A ∈ weightAtMost p _ _ 1 weightBound → k * (E : ℝ) + weightBound < N →
      SatisfiesConstraint p N y' (gridConstraint κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + baseMargin k s)))
        (embedBase (κ := κ) (φ := φ) (s := s) p n
            (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def TaylorRemainderConstraint : Prop := TranslatedWeightCongruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : PointBounds2 ι s (tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ),
        TupleCongruent p n y' (evaluationTuple (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n))
        (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ n s)) (otherWeight weightBound : ℝ),
      0 < (i : ℕ) → C ∈ weightAtMost p _ _ 1 otherWeight → A ∈ weightAtMost p _ _ 1 weightBound → otherWeight + weightBound < N →
      ∃ S : Finset (WittMultiIndex (fun _ : ι => n)), (∀ J ∈ S, indexWeight p 1 J ≤ 2 * baseMargin k s * N ∧
          embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weightAtMost p _ _ 1 otherWeight ∧
          ∀ i' : Fin s, i' < i → embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weightAtMost p _ _ (indicatorWeight2 (stageSlots κ i')) (2 * baseMargin k s * N)) ∧
        SatisfiesConstraint p N y' (gridConstraint κ n i) (embedBase (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (stageDifference (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def EmbeddedWeightBounds : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, embedBase (κ := κ) (φ := φ) (s := s) p n
      (wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weightAtMost p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 k) ∧
  ∀ B : WittMultiIndex (fun _ : κ => n), embedBase (κ := κ) (φ := φ) (s := s) p n
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
          (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) ∈
    weightAtMost p (defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B)

end ArithBounds.PrimeDefectBounds
