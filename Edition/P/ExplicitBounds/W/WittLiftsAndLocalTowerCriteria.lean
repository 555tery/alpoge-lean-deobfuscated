/- Reading edition
Defines finite places, normalized valuations, inertia, evaluation of integer polynomials,
and Witt vector lifting conditions used to state criteria producing small integer
relations for rational points.
-/

import P.ExplicitBounds.R.RescaledWittPrimeSelection

noncomputable section

namespace ArithBounds.Construction6

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField IsDedekindDomain

abbrev FinitePlace3 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def negLogValuation (w : FinitePlace3 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def LiesAbovePrime (w : FinitePlace3 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def normalizedOrder (w : FinitePlace3 L) (q : ℕ) (y : L) : ℝ :=
  (negLogValuation w y : ℝ) / (negLogValuation w (q : L) : ℝ)

def isInInertia (w : FinitePlace3 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def isInertiaFixed (w : FinitePlace3 L) (y : L) : Prop := ∀ g, isInInertia w g → g y = y

end

def evalSumHom {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def evalPolyAt {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evalSumHom c x) Θ

def coeffsAgreeBelow {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def hasSmallHeightRelation {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ ArithmeticCore.PolynomialBound κ m J H ∧ aeval t H = 0

def hasWittLiftRelation (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (y : CoordinateFamily p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, coeffsAgreeBelow n (aeval x D * y w) (aeval x (b w))) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y R

def wittHeightCriterion (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → ArithmeticCore.PolynomialBound k Q J D → (∀ f w, ArithmeticCore.PolynomialBound k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : Option φ →
          CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R f ∈ weightAtMost p _ _ 1 k ∧
            hasWittLiftRelation p n D (b f) (bi f) Q₀ (R f)) →
    hasSmallHeightRelation κ m J fun l => t (.inl l)

def wittHeightCriterionHolds : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, wittHeightCriterion σ ν ζ φ n k κ m J₀ Q

structure AlgebraicTower (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  numerators : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  divisors2 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  remainders : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  isArch : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (divisors2 f i).Monic

namespace AlgebraicTower

variable {γ σ ν η ζ φ : Type} (𝒜 : AlgebraicTower γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def IsGradeExposed : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (evalSumHom c x 𝒜.D) →
    evalPolyAt c x Θ 𝒜.W = 0 →
    IsUnit (evalPolyAt c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, evalPolyAt c x (evalPolyAt c x Θ (𝒜.numerators f i)) (𝒜.divisors2 f i) = 0

def WittEvaluationFactorization (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : CoordinateFamily p ζ S) (β : S), IsUnit ((evalSumHom c x 𝒜.D).coeff 0) →
    coeffsAgreeBelow n (evalPolyAt c x Θ 𝒜.W) 0 →
    (∀ i, (evalSumHom c x 𝒜.D).coeff 0 * Y i = (evalPolyAt c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, coeffsAgreeBelow n (evalSumHom c x 𝒜.D * Z i)
      (evalPolyAt c x (evalPolyAt c x Θ (𝒜.numerators f i)) (𝒜.remainders f i))) →
    (evalSumHom c x 𝒜.D).coeff 0 * β = (evalPolyAt c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def castRationalCoordinates (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def towerYValue (f : φ) (i : η) : L :=
  evalPolyAt c (castRationalCoordinates t L) ϑ (𝒜.y f i) / evalSumHom c (castRationalCoordinates t L) 𝒜.D

def towerBetaValue (f : φ) : L :=
  evalPolyAt c (castRationalCoordinates t L) ϑ (𝒜.be f) / evalSumHom c (castRationalCoordinates t L) 𝒜.D

def towerRootValue (f : φ) (i : ζ) : L := evalPolyAt c (castRationalCoordinates t L) ϑ (𝒜.numerators f i)

def towerCenterValue (f : φ) (i : ζ) : L :=
  evalPolyAt c (castRationalCoordinates t L) (𝒜.towerRootValue c t ϑ f i) (𝒜.remainders f i) /
    evalSumHom c (castRationalCoordinates t L) 𝒜.D

end AlgebraicTower

def towerHeightCriterion : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : AlgebraicTower γ (σ ⊕ ν) η ζ φ) (integerShift k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.divisors2 f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * ArithmeticCore.integerLogHeight (c g) ≤ J) → 𝒜.IsGradeExposed c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      evalSumHom c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.divisors2 f i).map (evalSumHom c t)).Separable) →
      M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → FinitePlace3 L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (evalSumHom c (AlgebraicTower.castRationalCoordinates t L))).Splits →
        (∀ f i, ((𝒜.divisors2 f i).map (evalSumHom c (AlgebraicTower.castRationalCoordinates t L))).Splits) →
        evalPolyAt c (AlgebraicTower.castRationalCoordinates t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.towerBetaValue c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, LiesAbovePrime (w q) q ∧ (∀ i, (w q).valuation L (𝒜.towerYValue c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.towerCenterValue c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.isArch (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, isInertiaFixed (w q) (𝒜.towerRootValue c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.towerYValue c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.towerCenterValue c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalizedOrder (w q) q (𝒜.towerBetaValue c t ϑ (cls q)) - 1 -
            if 𝒜.isArch (cls q) then (C * (integerShift + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.towerBetaValue c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
            (R : φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R f ∈ weightAtMost p _ _ 1 k ∧
              R f ∈ weightAtMost p _ _ (Sum.elim 0 1) integerShift ∧ 𝒜.WittEvaluationFactorization c p n f Q₀ (R f)) →
        hasSmallHeightRelation κ m J fun l => t (.inl l)

structure FrameSpecialization (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  twistedBlock : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

namespace FrameSpecialization

variable {γ Φ B : Type} {s : ℕ} (𝓜 : FrameSpecialization γ s Φ B) (c : γ → ℤ)

def parentCoords {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def IsGradeExposed : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (evalSumHom c T 𝓜.dl) →
    evalPolyAt c T Θ 𝓜.W = 0 →
    (∀ f, evalSumHom c T 𝓜.dl * v f = evalPolyAt c T Θ (𝓜.el f)) →
    IsUnit (evalPolyAt c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      evalPolyAt c T (evalPolyAt c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalSumHom c (𝓜.parentCoords v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalSumHom c (𝓜.parentCoords v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          evalSumHom c (𝓜.parentCoords v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def value2 (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evalPolyAt c (fun i => (t i : L)) ϑ (𝓜.el f) / evalSumHom c (fun i => (t i : L)) 𝓜.dl

open Classical in
def nonunitFrameIndicator (t : Fin s → ℚ) (ϑ : L) (w : FinitePlace3 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.value2 c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end FrameSpecialization

def tangentDeterminantBound : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : FrameSpecialization γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * ArithmeticCore.integerLogHeight (c g) ≤ J) → 𝓜.IsGradeExposed c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      evalSumHom c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (evalSumHom c t)).Separable) →
      E ≠ 0 → Q * ArithmeticCore.integerLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → FinitePlace3 L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (evalSumHom c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (evalSumHom c fun i => (t i : L))).Splits) →
        evalPolyAt c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, LiesAbovePrime (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, isInertiaFixed (w q) (𝓜.value2 c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalizedOrder (w q) q (𝓜.value2 c t ϑ (𝓜.twistedBlock (β q))) -
            𝓜.nonunitFrameIndicator c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.value2 c t ϑ (𝓜.twistedBlock βi))‖ →
        hasSmallHeightRelation κ m J t

end ArithBounds.Construction6
