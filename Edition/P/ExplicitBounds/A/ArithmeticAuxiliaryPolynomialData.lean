/- Reading edition
Defines auxiliary polynomial systems and explicit bounds, and states properties of
Frobenius lifts, integer heights, coprime factors and weighted sums of valuations.
-/

import P.ExplicitBounds.T.TruncatedWittPolynomialRelationToolkit

open scoped BigOperators
noncomputable section
namespace ArithBounds.Construction6
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def alternatingNullFamily {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def NullMembershipOfRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : CoordinateFamily p κ (TruncWittPoly K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : TruncWittPoly K n ι) (u : φ → TruncWittPoly K n ι)
    (𝒳 : Submodule K (TruncWittPoly K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ ArithmeticCore.relationSpace p K n k r * weightAtMost p _ K 1 k → a ∈ weightAtMost p _ K 1 1 →
    g ∈ weightAtMost p _ K 1 k → t ∈ weightAtMost p _ K 1 1 → w ∈ weightAtMost p _ K 1 1 → h ∈ weightAtMost p _ K 1 k →
    ℓ ∈ weightAtMost p _ K 1 1 → ℓ ∈ weightAtMost p _ K τ (γ 2) → 𝒳 ≤ weightAtMost p _ K 1 k → 𝒳 ≤ weightAtMost p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightAtMost p _ K 1 k, X - u f * B ∈ weightAtMost p _ K 1 k ∧
      X - u f * B ∈ weightAtMost p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ ArithmeticCore.relationSpace p K n k r * weightAtMost p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ ArithmeticCore.relationSpace p K n k r) * weightAtMost p _ K 1 k → ℓ - (t * h + v * w) ∈
        ArithmeticCore.relationSpace p K n k r →
    ℓ ∈ ArithmeticCore.null p K n k' r τ γ (alternatingNullFamily v u) 3

def frobeniusLiftProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, wittFrobeniusSubstitution p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (wittVariables p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : CoordinateFamily p κ (TruncWittPoly K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ ArithmeticCore.relationSpace p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      wittFrobeniusSubstitution p (fun _ : ι => n) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (integerWittPoint p K z) (wittFrobeniusSubstitution p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def ExistsHeightInCongruenceClass : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ ArithmeticCore.integerLogHeight (1 + a * d ^ E) ∧
    ArithmeticCore.integerLogHeight (1 + a * d ^ E) ≤ X + E * ArithmeticCore.integerLogHeight d + 2 ∧
        ArithmeticCore.integerLogHeight a ≤ X + 1

def IntegerLogHeightEvalBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, ArithmeticCore.integerLogHeight (F.coeff a) ≤ A) → (∀ l,
        ArithmeticCore.integerLogHeight (z l) ≤ B) →
      ArithmeticCore.integerLogHeight (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev FixedDegreeMultiIndex (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev ExtendedDegreeIndex (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ FixedDegreeMultiIndex σ κ ⊕ FixedDegreeMultiIndex σ κ × FixedDegreeMultiIndex σ κ ⊕
    FixedDegreeMultiIndex σ κ × FixedDegreeMultiIndex σ κ)

abbrev ReducedDegreeIndex (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ FixedDegreeMultiIndex σ κ × FixedDegreeMultiIndex σ κ)

def auxiliaryDegreeBound3 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def homogenizeToDegree3 {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def BoundedCommonDenominator2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ ArithmeticCore.integerLogHeight N ≤ Fintype.card ι * B ∧
      (∀ l, ArithmeticCore.integerLogHeight (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def coprimeFactorHeightBounds : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        ArithmeticCore.integerLogHeight (u f) ≤ ArithmeticCore.integerLogHeight (a f) ∧
            ArithmeticCore.integerLogHeight (A f) ≤ ArithmeticCore.integerLogHeight (a f) ∧
            ArithmeticCore.integerLogHeight (B f) ≤ ArithmeticCore.integerLogHeight b ∧
            ArithmeticCore.integerLogHeight (lam f) ≤ ArithmeticCore.integerLogHeight (a f) ∧
        ArithmeticCore.integerLogHeight (mu f) ≤ ArithmeticCore.integerLogHeight b + ArithmeticCore.integerLogHeight (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, ArithmeticCore.integerLogHeight (u f)

def valuationSumScaling : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev HomogeneousSystemVariable (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev HomogeneousSystemIndex (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def auxiliaryVariableProduct (σ ν : Type) (T : Finset φ) : MvPolynomial (HomogeneousSystemVariable σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def selectedBaseVariable (σ : Type) (f : Option φ) : MvPolynomial (HomogeneousSystemVariable σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def homogeneousDenominator : MvPolynomial (HomogeneousSystemVariable σ ν φ) ℤ :=
  rename .inl (homogenizeToDegree3 k D) * (selectedBaseVariable bi σ none * auxiliaryVariableProduct σ ν Finset.univ)

def homogeneousSystemPolynomial : HomogeneousSystemIndex ζ φ → MvPolynomial (HomogeneousSystemVariable σ ν φ) ℤ
  | .inl (f, w) => rename .inl (homogenizeToDegree3 k (b f w)) * (X (.inr (.inl f)) *
      selectedBaseVariable bi σ none * auxiliaryVariableProduct σ ν Finset.univ)
  | .inr (f, i) => rename .inl (homogenizeToDegree3 k D) * (auxiliaryVariableProduct σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * selectedBaseVariable bi σ (some f) * X (.inr (.inl none)) ^ a
      else selectedBaseVariable bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def auxiliaryWeightBound2 (n k k' firstParam secondParam degreeParam2 extraParam : ℕ) : ℕ :=
  8 * (n * k + 2) * (degreeParam2 + 1) * (firstParam + secondParam + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * extraParam + n * k + 3

end ArithBounds.Construction6
