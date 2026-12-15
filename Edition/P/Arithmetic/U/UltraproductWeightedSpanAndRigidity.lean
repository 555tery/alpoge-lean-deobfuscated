/- Reading edition
Defines generic sequences in ultraproduct systems and formulates reductions from
polynomial energy bounds to weighted spanning families and bounds on balanced determinant
ratios.
-/

module
public import P.Arithmetic.U.UniformProjectiveDynamicsBounds
public import P.Vojta.U.UltraproductPrimeSelectionFramework
public import P.Vojta.P.PeriodRepresentationReductionChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module MvPolynomial Filter Height Real
open ArithmeticCore.V (RationalPoint2)
open ArithmeticCore.V.AbcCriteria (BoundedUltraproduct placeNorm BoundedUltraproductExists)

abbrev IndexSet : Type := Option Nat.Primes

def ShiftChainCondition (y : IndexSet → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def weightedMinorHeight3 {r t : ℕ} (y : Fin t → IndexSet → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  placeNorm w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def weightedGaussNorm {t : ℕ} (y : Fin t → IndexSet → ℝ) (w : IndexSet) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, placeNorm w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def HasWeightedPolynomialLowerBound {t : ℕ} (y : Fin t → IndexSet → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : IndexSet → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (weightedGaussNorm y w (Λ (σ w)))
def HasBoundedWeightedSpan {t : ℕ} (y : Fin t → IndexSet → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ weightedMinorHeight3 y B ≤ e
def WeightedSpanBoundFromPolynomialEstimates : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → IndexSet → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, ShiftChainCondition (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → HasWeightedPolynomialLowerBound y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      HasBoundedWeightedSpan y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure InfiniteDepthScaling : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : BoundedUltraproduct U J fun _ => ℚ

def InfiniteDepthScaling.IsMember2 (𝒮 : InfiniteDepthScaling) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def InfiniteDepthScaling.support2 (𝒮 : InfiniteDepthScaling) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : IndexSet) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (placeNorm w (𝒮.𝔸.val i (g a)))

def PrimeCertificateSupportBound : Prop := ∀ (𝒮 : InfiniteDepthScaling) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : RationalPoint2 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : IndexSet → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.support2 g (V (σ w)) i w

structure System extends InfiniteDepthScaling where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  bounded_images_form_sublattice : ∀ j x, toInfiniteDepthScaling.IsMember2 (P (j + 1)) x → toInfiniteDepthScaling.IsMember2 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toInfiniteDepthScaling.IsMember2 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  noLinear : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  adjoinTop : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev CoordSpace : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def ForGenericSequence (S : Set 𝒯.𝔸.L) (x : 𝒯.CoordSpace) : Prop := (∀ j, 𝒯.toInfiniteDepthScaling.IsMember2 (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, placeNorm (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def IsSuccessivelyGeneric (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.CoordSpace) : Prop := ∀ b, 𝒯.ForGenericSequence (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def sequenceMinor (x : ℕ → 𝒯.CoordSpace) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def monomialEvaluationSpan (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.CoordSpace) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def GenericWeightedEvaluationCondition (Q : ∀ t : ℕ, (ℕ → Fin t → IndexSet → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.IsSuccessivelyGeneric S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → IndexSet → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, ShiftChainCondition (v i b) (C b * 𝒯.J i) ∧ ShiftChainCondition (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.monomialEvaluationSpan i Δ k x t)
        (fun i => 𝒯.monomialEvaluationSpan i 1 (k + c) x t) ((k + 1) * ε)
end System

def GenericPointExistenceAndLift : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toInfiniteDepthScaling.IsMember2 (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.ForGenericSequence S x ∧ 𝒯.toInfiniteDepthScaling.IsMember2 P' x) ∧
  ∀ x, 𝒯.ForGenericSequence (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.ForGenericSequence S (c • lift 𝒯.f x)
def RepresentsUpperLevels : Prop := ∀ 𝒯 : System, 𝒯.GenericWeightedEvaluationCondition fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  HasWeightedPolynomialLowerBound (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def IsFlatAt : Prop := ∀ 𝒯 : System, 𝒯.GenericWeightedEvaluationCondition fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  HasBoundedWeightedSpan (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def GenericBalancedMinorRatioCondition : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.IsSuccessivelyGeneric S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.SmallHeight (𝒯.sequenceMinor x s₁ * 𝒯.sequenceMinor x s₂ / (𝒯.sequenceMinor x s₃ * 𝒯.sequenceMinor x s₄))

def RepresentationToSupportReduction : Prop := (ArithmeticCore.V.RepresentationRelationsHold fun _ => True) → PrimeCertificateSupportBound
def EnergyToWeightedSpanReduction : Prop := WeightedSpanBoundFromPolynomialEstimates → RepresentsUpperLevels → IsFlatAt
def BalancedMinorRatiosFromFlatness : Prop := IsFlatAt → GenericBalancedMinorRatioCondition
def FirstLevelBoundFromGenericity : Prop := BoundedUltraproductExists → GenericPointExistenceAndLift → GenericBalancedMinorRatioCondition → InvariantSetBoundAtDegree 1

end ArithmeticCore.UltraproductHeights
