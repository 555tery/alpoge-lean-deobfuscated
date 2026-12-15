/- Reading edition
Defines places, normalized valuations, inertia and Witt-vector certificate identities,
then states criteria where bounded certificates yield a nonzero bounded integer polynomial
vanishing at a rational point.
-/

module
public import P.Arithmetic.U.UniformPrimeSelectionFromModelBounds
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField IsDedekindDomain

abbrev pairConsistencyIndicator (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def ord2 (w : pairConsistencyIndicator L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : pairConsistencyIndicator L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def normalizedValue2 (w : pairConsistencyIndicator L) (q : ℕ) (y : L) : ℝ := (ord2 w y : ℝ) / (ord2 w (q : L) : ℝ)
def ActsTriviallyOnResidueField2 (w : pairConsistencyIndicator L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def IsFixedByInertia (w : pairConsistencyIndicator L) (y : L) : Prop := ∀ g, ActsTriviallyOnResidueField2 w g → g y = y
end

def evalParameters {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def evalConstraintExpr {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evalParameters c x) Θ
def WittCoeffAgreement {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def IsTranslationBound {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ SmallHeight κ m J H ∧ aeval t H = 0

def wittCertificateIdentity (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (y : CoordinateFamily p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, WittCoeffAgreement n (aeval x D * y w) (aeval x (b w))) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y R
def rationalPointCriterion (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → SmallHeight k Q J D → (∀ f w, SmallHeight k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : Option φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R f ∈ weightAtMost p _ _ 1 k ∧ wittCertificateIdentity p n D (b f) (bi f) Q₀ (R f)) →
    IsTranslationBound κ m J fun l => t (.inl l)
def ValuationLowerBound2 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, rationalPointCriterion σ ν ζ φ n k κ m J₀ Q

structure MonicPolynomialData (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  exceptionRateNNReal : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  secondaryRate : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  extraSets : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  isActive2 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (secondaryRate f i).Monic
namespace MonicPolynomialData
variable {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def IsGradeExposed : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (evalParameters c x 𝒜.D) → evalConstraintExpr c x Θ 𝒜.W = 0 →
  IsUnit (evalConstraintExpr c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, evalConstraintExpr c x (evalConstraintExpr c x Θ (𝒜.exceptionRateNNReal f i)) (𝒜.secondaryRate f i) = 0
def CoordDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : CoordinateFamily p ζ S) (β : S), IsUnit ((evalParameters c x 𝒜.D).coeff 0) → WittCoeffAgreement n (evalConstraintExpr c x Θ 𝒜.W) 0 →
    (∀ i, (evalParameters c x 𝒜.D).coeff 0 * Y i = (evalConstraintExpr c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, WittCoeffAgreement n (evalParameters c x 𝒜.D * Z i) (evalConstraintExpr c x (evalConstraintExpr c x Θ (𝒜.exceptionRateNNReal f i)) (𝒜.extraSets f i))) →
    (evalParameters c x 𝒜.D).coeff 0 * β = (evalConstraintExpr c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def point2 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def normalizedY (f : φ) (i : η) : L := evalConstraintExpr c (point2 t L) ϑ (𝒜.y f i) / evalParameters c (point2 t L) 𝒜.D
def normalizedBe (f : φ) : L := evalConstraintExpr c (point2 t L) ϑ (𝒜.be f) / evalParameters c (point2 t L) 𝒜.D
def evaluatedRoot (f : φ) (i : ζ) : L := evalConstraintExpr c (point2 t L) ϑ (𝒜.exceptionRateNNReal f i)
def normalizedTraceOrthogonalCenter (f : φ) (i : ζ) : L := evalConstraintExpr c (point2 t L) (𝒜.evaluatedRoot c t ϑ f i) (𝒜.extraSets f i) / evalParameters c (point2 t L) 𝒜.D
end MonicPolynomialData
def algebraicPointCriterion : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (integerShift k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.secondaryRate f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * integerLogHeight (c g) ≤ J) → 𝒜.IsGradeExposed c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → evalParameters c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.secondaryRate f i).map (evalParameters c t)).Separable) →
      M ≠ 0 → integerLogHeight M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → pairConsistencyIndicator L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (evalParameters c (MonicPolynomialData.point2 t L))).Splits →
        (∀ f i, ((𝒜.secondaryRate f i).map (evalParameters c (MonicPolynomialData.point2 t L))).Splits) → evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.normalizedBe c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.normalizedY c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.normalizedTraceOrthogonalCenter c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.isActive2 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, IsFixedByInertia (w q) (𝒜.evaluatedRoot c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.normalizedY c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.normalizedTraceOrthogonalCenter c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (normalizedValue2 (w q) q (𝒜.normalizedBe c t ϑ (cls q)) - 1 - if 𝒜.isActive2 (cls q) then (C * (integerShift + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (R : φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R f ∈ weightAtMost p _ _ 1 k ∧
              R f ∈ weightAtMost p _ _ (Sum.elim 0 1) integerShift ∧ 𝒜.CoordDual c p n f Q₀ (R f)) →
        IsTranslationBound κ m J fun l => t (.inl l)

structure ImportedModel (γ : Type) (s : ℕ) (Φ B : Type) where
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
  hRankLe3 : ∀ β, rk β ≤ s
  base_eq : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ImportedModel
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def IsGradeExposed : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (evalParameters c T 𝓜.dl) →
  evalConstraintExpr c T Θ 𝓜.W = 0 → (∀ f, evalParameters c T 𝓜.dl * v f = evalConstraintExpr c T Θ (𝓜.el f)) →
  IsUnit (evalConstraintExpr c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ evalConstraintExpr c T (evalConstraintExpr c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, evalParameters c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * evalParameters c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * evalParameters c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evalConstraintExpr c (fun i => (t i : L)) ϑ (𝓜.el f) / evalParameters c (fun i => (t i : L)) 𝓜.dl
open Classical in
def firstErrorBound (t : Fin s → ℚ) (ϑ : L) (w : pairConsistencyIndicator L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ImportedModel
def valuationModelCriterion : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * integerLogHeight (c g) ≤ J) → 𝓜.IsGradeExposed c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evalParameters c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (evalParameters c t)).Separable) →
      E ≠ 0 → Q * integerLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → pairConsistencyIndicator L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (evalParameters c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (evalParameters c fun i => (t i : L))).Splits) → evalConstraintExpr c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, IsFixedByInertia (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (𝓜.val c t ϑ (𝓜.twistedBlock (β q))) - 𝓜.firstErrorBound c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.twistedBlock βi))‖ →
        IsTranslationBound κ m J t

end ArithmeticCore.UniformSelection.Core
