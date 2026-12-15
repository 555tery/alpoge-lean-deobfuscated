/- Reading edition
States character evaluation identities, truncated duality, representation factorization,
graded bounds, prefix cancellation, and tail comparisons used to construct approximate
lifts of Witt representations.
-/

import P.NumberFields.W.WittCharacterProducts

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
  AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

def BranchSelectorEvaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : CoordinateFamily p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (branchSelector p dep c l i x) = wittCharacterSeries c (dep l) (iterateWittFrobenius p i (z l)) x

def IntegerCharacterSpecialization : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), wittCharacterProduct dep c K (integerWittPoint p K z) =
      integerCharacterPolynomial p dep c K z

def CharacterConstantCoeffOne : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : CoordinateFamily p ι K), c 0 = 1 → constantCoeff (wittCharacterProduct dep c K y) = 1

def CharacterGeneratorEvaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : CoordinateFamily p ι K,
      gen dep K ν (wittCharacterProduct dep c K y) =
        ev A dep (CoordinateFamily.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i))

def TruncatedCharacterDuality : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), IsWittCharacterSequence p c → ∀ N : ℝ, N ≤ p →
    ∃ π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : WittMultiIndex dep | S (reversedSlotDegree p a)}).map π =
        truncatedAnnihilator p dep K N (restrictSupport K {a : WittMultiIndex dep | ¬ S (slotDegree p a)})) ∧
      ∀ (y : CoordinateFamily p ι K) (B M : Submodule K (CoordPolynomial K dep)), B.map π = truncatedAnnihilator p dep K N M →
        (B.map (LinearMap.mulLeft K (wittCharacterProduct dep c K y))).map π =
          truncatedAnnihilator p dep K N (M.comap (translateWitt dep K y).toLinearMap)

def WittRepresentationFactorization : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : WittMultiIndex (slotLengths dep) →₀ E) (ht : IsWittRepresentation p K t) (f :
      A →ₐ[K] E) (T : CoordPolynomial A (slotLengths dep)),
    IsWittCharacterSequence p c → (∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) → Function.Injective f →
    IsWittExponential p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : CoordinateFamily p (CoordIndex dep) K, f (ev A (slotLengths dep) (CoordinateFamily.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : CoordIndex dep → ℕ → A) (M : ℕ), SignedDigitExpansion p (weightedColumnBlocks ht f) D n ∧
        (∀ β : CoordIndex dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : CoordinateFamily p (CoordIndex dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A)
            (iterateWittFrobenius p i (x β))) (n β i))

def NegativePrefixDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ)
  (n : CoordIndex dep → ℕ → A), SignedDigitExpansion p F D n → IsWittCharacterSequence p c → ∀ (β : CoordIndex dep) (ξ : WittVector p K),
    negativePrefixProduct c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def PrefixCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ)
  (n : CoordIndex dep → ℕ → A), SignedDigitExpansion p F D n → IsWittCharacterSequence p c →
      ∀ (β : CoordIndex dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p i ξ)) (n β i)) *
        negativePrefixProduct c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p (D + k) ξ)) (n β (D + k))

def TailPolynomialEvaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ) (n : CoordIndex dep → ℕ → A), SignedDigitExpansion p F D n →
      IsWittCharacterSequence p c →
    ∀ (y : CoordinateFamily p ι K) (x : CoordinateFamily p (CoordIndex dep) K),
      (∀ β : CoordIndex dep, iterateWittFrobenius p (D + β.1.2) (x β) = iterateWittFrobenius p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (CoordinateFamily.map (algebraMap K A) y) (tailWittPolynomial p c D n) =
        ∏ β : CoordIndex dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          wittCharacterSeries c (β.1.2 + 1) (WittVector.map (algebraMap K A) (iterateWittFrobenius p (D + k) (x β))) (n β (D + k))

def RefactorizationErrorBound : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : StructuralData K A (CoordIndex dep → ℕ)) (D : ℕ) (n : CoordIndex dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    Refactorization p c F D n M ν → SignedDigitExpansion p F D n → IsWittCharacterSequence p c → ∀ y : CoordinateFamily p ι K,
      ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1) (WittVector.map (algebraMap K A)
          (iterateWittFrobenius p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (CoordinateFamily.map (algebraMap K A) y) (tailWittPolynomial p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def ApproximateCharacterLift : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), IsWittCharacterSequence p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : WittMultiIndex (slotLengths dep) →₀ E), IsWittRepresentation p K t →
    (∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) →
    ∃ (ϱ : CoordPolynomial K dep →ₐ[K] E) (ν : CoordIndex dep → E), Lift p K D t (integerCharacterPolynomial p dep c K) ϱ ν ∧
      ∀ (x : CoordinateFamily p (CoordIndex dep) K) (y : CoordinateFamily p ι K),
        (∀ β : CoordIndex dep, iterateWittFrobenius p (D + β.1.2) (x β) = iterateWittFrobenius p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ gradedPiece p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (wittCharacterProduct dep c K y) - val t x * J ∈ gradedPiece p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
