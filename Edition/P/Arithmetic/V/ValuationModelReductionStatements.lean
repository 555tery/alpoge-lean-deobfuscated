/- Reading edition
Defines auxiliary model compatibility and the arithmetic, Witt polynomial, and height
estimates used to reduce the valuation model criterion to the algebraic point criterion.
-/

module
public import P.Arithmetic.C.CriterionImplicationChain
public import P.Arithmetic.W.WittReductionCases
public import P.Arithmetic.I.InertiaFixedIntegralValuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.UniformSelection.Core

abbrev PrimeClassIndex (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def PrimeClassIndex.exponent17 (f : PrimeClassIndex B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def PrimeClassIndex.firstErrorBound (f : PrimeClassIndex B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def PrimeClassIndex.scalingExponent (l c W : ℕ) (f : PrimeClassIndex B s A) : ℕ :=
  if f.2.1 = 0 then (if f.exponent17 = 0 then 0 else min (l + c + ∑ i, (f.exponent17 i).natAbs) W) else W

abbrev AuxiliaryModel (γ Φ B : Type) (s A : ℕ) :=
  MonicPolynomialData γ (Fin s ⊕ PrimeClassIndex B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (PrimeClassIndex B s A)

def IsAuxiliaryModel (𝓜 : ImportedModel γ s Φ B) (l c W D₀ : ℕ) (𝒜 : AuxiliaryModel γ Φ B s A) : Prop :=
  let renameInl := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.isActive2 f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map renameInl ∧ (∀ f, 𝒜.secondaryRate f none = Polynomial.X ∧ 𝒜.exceptionRateNNReal f none = 0) ∧
  (∀ f i, 𝒜.secondaryRate f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map renameInl ∧ 𝒜.exceptionRateNNReal f (some i) = (𝓜.el (𝓜.fr f.1 i)).map renameInl) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ PrimeClassIndex B s A × Bool → S) (Θ : S),
    let D := evalParameters κ x 𝒜.D
    let dl := evalParameters κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => evalConstraintExpr κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * evalConstraintExpr κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ evalConstraintExpr κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.exponent17 i + f.firstErrorBound)).toNat * evalConstraintExpr κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.exponent17 i + f.firstErrorBound).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.scalingExponent l c W * evalConstraintExpr κ x Θ (𝒜.be f) = D * el (𝓜.twistedBlock f.1) ^ l ∧
      evalConstraintExpr κ x 0 (𝒜.extraSets f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.exponent17 i).toNat * evalConstraintExpr κ x Ξ (𝒜.extraSets f (some i)) = D * u ^ (-f.exponent17 i).toNat * Ξ

def AuxiliaryModelExists : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : ImportedModel γ s Φ B) (stage4 : PrimeClassIndex B s A),
  ∃ 𝒜 : AuxiliaryModel γ Φ B s A, 𝒜.inf = stage4 ∧ IsAuxiliaryModel 𝓜 l c W D₀ 𝒜

def UniversalChartTreeExists : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.IsGradeExposed c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : ChartTree ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.squareInterp β = M.gen (𝓜.twistedBlock β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (evalParameters c T 𝓜.dl) → evalConstraintExpr c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, evalParameters c T 𝓜.dl * χ (M.gen f) = evalConstraintExpr c T Θ (𝓜.el f)

def AuxiliaryModelCoordDualBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : AuxiliaryModel γ Φ B s A), IsAuxiliaryModel 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.IsGradeExposed κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
        (R : PrimeClassIndex B s A → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weightAtMost p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ weightAtMost p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ weightAtMost p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.CoordDual κ p (2 ^ l + 1) f Q₀ (R f)

def WittPolynomialReduction : Prop := UniversalChartTreeExists → (∀ (p : ℕ) [Fact p.Prime], ChartTreeReductionBound p (PrimeCoordinates.PrimeFieldClosure p)) → AuxiliaryModelCoordDualBound

def ModelValueDenominatorAndHeightBound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, integerLogHeight (κ g) ≤ J) → 𝓜.IsGradeExposed κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evalParameters κ t 𝓜.dl ≠ 0 →
    evalConstraintExpr κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ integerLogHeight v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def PrimeClassValuationInequality : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ classOffset δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (twistedBlock : B → Φ) (w : Nat.Primes → pairConsistencyIndicator L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + classOffset ≤ A → v ≠ 0 → E ≠ 0 → integerLogHeight v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, IsFixedByInertia (w q) (x (fr (β q) i)))) →
  ∃ (a : PrimeClassIndex B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → PrimeClassIndex B s A)
    (stage4 : PrimeClassIndex B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : PrimeClassIndex B s A => x (twistedBlock f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.scalingExponent l c W)
    let All := fun (f : PrimeClassIndex B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.exponent17 i + f.firstErrorBound) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.exponent17 i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All stage4 (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (x (twistedBlock (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (twistedBlock βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (integerLogHeight E + δ ^ 2) ≤
      (∑ q ∈ Ps, (normalizedValue2 (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (classOffset : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b stage4)‖

def NormalizedOrderDenominatorBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : pairConsistencyIndicator L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |normalizedValue2 w q y| ≤ padicValInt q v

def NormalizedOrderLaws : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : pairConsistencyIndicator L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → normalizedValue2 w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → normalizedValue2 w q (y * y') = normalizedValue2 w q y + normalizedValue2 w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ normalizedValue2 w q y) ∧ (w.valuation L y = 1 ↔ normalizedValue2 w q y = 0)

def BoundedRounding : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def PrimeClassMultipliers : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (multiplier4 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → multiplier4 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = integerLogHeight v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * integerLogHeight v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = multiplier4 q

def ExceptionalPrimeLogBound2 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ integerLogHeight v / A + integerLogHeight E + δ ^ 2

def ArchimedeanScaling : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def ArchimedeanScalingReduction : Prop := BoundedRounding → ArchimedeanScaling

def ValuationBoundOfArithmeticInputs : Prop := InertiaFixedValuationInteger → NormalizedOrderDenominatorBound → NormalizedOrderLaws → BoundedRounding → PrimeClassMultipliers → ExceptionalPrimeLogBound2 → ArchimedeanScaling → PrimeClassValuationInequality

def ValuationModelReduction : Prop := AuxiliaryModelExists → AuxiliaryModelCoordDualBound → ModelValueDenominatorAndHeightBound → PrimeClassValuationInequality → PrimeClassMultipliers → algebraicPointCriterion → valuationModelCriterion

end ArithmeticCore.UniformSelection.Approximation3
