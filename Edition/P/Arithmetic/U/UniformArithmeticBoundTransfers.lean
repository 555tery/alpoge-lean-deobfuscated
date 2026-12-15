/- Reading edition
Defines uniform size and threshold bounds for successive arithmetic statements and
composes their reductions to derive an explicit uniform bound for imported models.
-/

module
public import P.Arithmetic.C.CriterionImplicationChain
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Height4
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField IsDedekindDomain Filter
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def BoundedCoeffPoly (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded2 g (q.coeff k)
def schemeDataBounded (g : ℕ) {γ ι η ζ φ : Type} (𝒜 : MonicPolynomialData γ ι η ζ φ) : Prop :=
  Bounded2 g 𝒜.D ∧ BoundedCoeffPoly g 𝒜.W ∧ (∀ f, BoundedCoeffPoly g (𝒜.be f)) ∧ (∀ f i, BoundedCoeffPoly g (𝒜.y f i)) ∧
    (∀ f i, BoundedCoeffPoly g (𝒜.exceptionRateNNReal f i)) ∧ (∀ f i, BoundedCoeffPoly g (𝒜.secondaryRate f i)) ∧ ∀ f i, BoundedCoeffPoly g (𝒜.extraSets f i)
def BoundedModel (g : ℕ) {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) : Prop :=
  Bounded2 g 𝓜.dl ∧ BoundedCoeffPoly g 𝓜.W ∧ (∀ f, BoundedCoeffPoly g (𝓜.el f)) ∧ (∀ f, BoundedCoeffPoly g (𝓜.mp f)) ∧
    ∀ β, Bounded2 g (𝓜.P β)

theorem eventually_bounded7 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, Bounded2 g P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop (∑ a ∈ P.support, (P.coeff a).natAbs)]
    with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem eventually_bounded_univariate {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : ∀ᶠ g in atTop, BoundedCoeffPoly g q := by
  filter_upwards [eventually_ge_atTop q.natDegree,
    (Filter.eventually_all_finset q.support).2 fun k _ => eventually_bounded7 (q.coeff k)] with g h₁ h₂
  refine ⟨h₁, fun k => ?_⟩
  by_cases hk : q.coeff k = 0
  · rw [hk]
    exact ⟨by simp, by simp⟩
  · exact h₂ k (Polynomial.mem_support_iff.2 hk)

theorem eventually_bounded_scheme_data {γ ι η ζ φ : Type} [Finite η] [Finite ζ] [Finite φ] (𝒜 : MonicPolynomialData γ ι η ζ φ) :
    ∀ᶠ g in atTop, schemeDataBounded g 𝒜 :=
  (eventually_bounded7 _).and <| (eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_bounded_univariate _).and
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_bounded_univariate _)

theorem eventually_bounded_imported_model {γ Φ B : Type} [Finite Φ] [Finite B] {s : ℕ} (𝓜 : ImportedModel γ s Φ B) :
    ∀ᶠ g in atTop, BoundedModel g 𝓜 :=
  (eventually_bounded7 _).and <| (eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_bounded_univariate _).and <|
    (eventually_all.2 fun _ => eventually_bounded_univariate _).and (eventually_all.2 fun _ => eventually_bounded7 _)

def wittSubspaceBoundAt (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : JetCoeffIndex K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0 → WittPolynomialConditions p K n den num e u k P → ∃ 𝒳, WittSubspaceConditions p K n den num e u a t κ E k' P 𝒳
def integerVanishingAt (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → SmallHeight k Q J den → (∀ l, SmallHeight k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, integerLogHeight (z (.inl (u f))) / J → M ≠ 0 → integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) τ γ,
        WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ SmallHeight κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
def schemeTranslationBoundAt {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ n C integerShift k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * integerLogHeight (c g) ≤ J) → 𝒜.IsGradeExposed c →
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
def modelTranslationBoundAt {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * integerLogHeight (c g) ≤ J) → 𝓜.IsGradeExposed c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evalParameters c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (evalParameters c t)).Separable) →
      E ≠ 0 → Q * integerLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → pairConsistencyIndicator L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (evalParameters c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (evalParameters c fun i => (t i : L))).Splits) → evalConstraintExpr c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, IsFixedByInertia (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (normalizedValue2 (w q) q (𝓜.val c t ϑ (𝓜.twistedBlock (β q))) - 𝓜.firstErrorBound c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.twistedBlock βi))‖ →
        IsTranslationBound κ m J t

def UniformRelationBound (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card α + Fintype.card β + Fintype.card σ + Fintype.card φ ≤ g →
    integerVanishingAt α β σ φ n k (ackermannBound2 g) m (dyadicThreshold g m) (dyadicThreshold g m)
def uniformRationalBound (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k g m : ℕ), 0 < n → 0 < k →
    n + k + Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ ≤ g →
    rationalPointCriterion σ ν ζ φ n k (ackermannBound2 g) m (dyadicThreshold g m) (dyadicThreshold g m)
def uniformSchemeTranslationBound (transferCost : ℕ → ℕ → ℕ) (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (δ n : ℕ) (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (integerShift k g m : ℕ), 0 < n → 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.secondaryRate f i).natDegree ≤ δ) →
    δ + n + integerShift + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ +
      Fintype.card φ ≤ g → schemeDataBounded g 𝒜 → schemeTranslationBoundAt 𝒜 δ n (transferCost δ n) integerShift k (ackermannBound2 g) m (dyadicThreshold g m) (dyadicThreshold g m)
def uniformModelTranslationBound (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (k g m : ℕ), 0 < s → 0 < k →
    s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g → BoundedModel g 𝓜 →
    modelTranslationBoundAt 𝓜 k (ackermannBound2 g) m (dyadicThreshold g m) (dyadicThreshold g m)

theorem witt_subspace_bound_iff : wittSubspaceExistence ↔ ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, wittSubspaceBoundAt s n k t a κ E k' :=
  Iff.rfl

variable {transferCost : ℕ → ℕ → ℕ} {ackermannBound2 : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ}

theorem UniformRelationBound.decomposition2 (h : UniformRelationBound ackermannBound2 dyadicThreshold) : HasSmallRelation3 :=
  fun α β σ φ _ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h α β σ φ n k _ m hn hk le_rfl⟩⟩

theorem uniformRationalBound.orbitPoint (h : uniformRationalBound ackermannBound2 dyadicThreshold) : ValuationLowerBound2 :=
  fun σ ν ζ φ _ _ _ _ n k hn hk => ⟨_, fun m => ⟨_, _, h σ ν ζ φ n k _ m hn hk le_rfl⟩⟩

theorem uniformSchemeTranslationBound.algebraicPointCriterion2 (h : uniformSchemeTranslationBound transferCost ackermannBound2 dyadicThreshold) : algebraicPointCriterion := by
  intro δ n hn
  refine ⟨transferCost δ n, fun γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 integerShift k hk hW hm => ?_⟩
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (δ + n + integerShift + k + Fintype.card γ + Fintype.card σ + Fintype.card ν +
    Fintype.card η + Fintype.card ζ + Fintype.card φ)).and (eventually_bounded_scheme_data 𝒜)).exists
  exact ⟨_, fun m => ⟨_, _, h δ n γ σ ν η ζ φ 𝒜 integerShift k g m hn hk hW hm hg hb⟩⟩

theorem uniformModelTranslationBound.valuation_criterion_of_bound (h : uniformModelTranslationBound ackermannBound2 dyadicThreshold) : valuationModelCriterion := by
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨g, hg, hb⟩ := ((eventually_ge_atTop (s + k + Fintype.card γ + Fintype.card Φ + Fintype.card B)).and
    (eventually_bounded_imported_model 𝓜)).exists
  exact ⟨_, fun m => ⟨_, _, h γ Φ B s 𝓜 k g m hs hk hg hb⟩⟩

def rescaledThreshold (size : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := (dyadicThreshold (size g) m + 1) * size g
def VanishingImpliesUniformBound (ackermannBound2 : ℕ → ℕ) (size : ℕ → ℕ → ℕ) : Prop :=
  ∀ B : ℕ → ℕ, uniformIntegerVanishing B → UniformRelationBound ackermannBound2 fun g m => (B (size g m) + 1) * size g m
def integerToRationalTransfer (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), UniformRelationBound ackermannBound2 dyadicThreshold → uniformRationalBound (ackermannBound2 ∘ size) (rescaledThreshold size dyadicThreshold)
def rationalToSchemeTransfer (transferCost : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), uniformRationalBound ackermannBound2 dyadicThreshold → uniformSchemeTranslationBound transferCost (ackermannBound2 ∘ size) (rescaledThreshold size dyadicThreshold)
def schemeToModelTransfer (transferCost : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), uniformSchemeTranslationBound transferCost ackermannBound2 dyadicThreshold → uniformModelTranslationBound (ackermannBound2 ∘ size) (rescaledThreshold size dyadicThreshold)

theorem uniform_model_bound_of_transfers {B : ℕ → ℕ} {degreeBound6 : ℕ → ℕ → ℕ} {size₁ size₂ auxSize2 : ℕ → ℕ} (hB : uniformIntegerVanishing B)
    (h₀ : VanishingImpliesUniformBound ackermannBound2 degreeBound6) (h₁ : integerToRationalTransfer size₁) (h₂ : rationalToSchemeTransfer transferCost size₂) (h₃ : schemeToModelTransfer transferCost auxSize2) :
    uniformModelTranslationBound (((ackermannBound2 ∘ size₁) ∘ size₂) ∘ auxSize2) (rescaledThreshold auxSize2 (rescaledThreshold size₂ (rescaledThreshold size₁
      fun g m => (B (degreeBound6 g m) + 1) * degreeBound6 g m))) :=
  h₃ _ _ (h₂ _ _ (h₁ _ _ (h₀ B hB)))

end ArithmeticCore.UniformSelection.Height4
