/- Reading edition
Formulates the quantitative statements of the reduction chain, covering complexity bounds
for auxiliary data, Witt-vector membership bounds, specialization heights, small
determinant bases, unit adjustments, and the implications linking them via growth lifts.
-/

import P.ExplicitBounds.E.EffectiveGrowthAndHeightReductionChain
import P.ExplicitBounds.P.PeriodTransferConditions

noncomputable section
namespace ArithBounds.EffectiveChain

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module _root_.StatementData
    PeriodBounds.QuotientAndDeterminantSizeBounds
open Fintype (card)
variable (G : ℕ → ℕ)

def complexityBounded (g : ℕ) {γ ι ζ φ : Type} (𝒜 : MonicEquationData γ ι ζ φ) : Prop :=
  ArithmeticCore.V.Vojta.Bounded2 g 𝒜.D ∧ ArithmeticCore.V.Vojta.UnivariateCoefficientBound g 𝒜.W ∧
    (∀ f i, ArithmeticCore.V.Vojta.UnivariateCoefficientBound g (𝒜.z f i)) ∧
        ∀ f, ArithmeticCore.V.Vojta.UnivariateCoefficientBound g (𝒜.β f)

def heightAlgebraicity {γ σ ν ζ φ : Type} (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → vanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evalParamsAndVars c t 𝒜.D ≠ 0 → evalAtRoot c t ϑ 𝒜.W = 0 →
      (∀ f, evalAtRoot c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (evalAtRoot c t ϑ (𝒜.z (b w) i) / evalParamsAndVars c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (evalAtRoot c t ϑ (𝒜.z (a v) i) / evalParamsAndVars c t 𝒜.D) ≤ 1) →
      δ * J ≤ negativeLocalLogSum
          (fun f => evalAtRoot c t ϑ (𝒜.β f) / evalParamsAndVars c t 𝒜.D) a b →
      hasSmallHeightRelation e (r * J) fun l => t (.inl l)

def _root_.ArithmeticCore.V.Vojta.TransferCertificate.holdsForDegree (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.hasSimpleRootsOffDenominator I → 𝒜.hasBoundedWittRelations I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    complexityBounded g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ heightAlgebraicity 𝒜 I d e δ C r ρ

def wittMembershipBound : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → Construction6.denominatorPower p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  CoordinateDualityTransfer p K n den num e u τ γ κ k →
    BoundedFrobeniusLiftReduction p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def modularMembershipToRelation : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  ArithmeticCore.V.Vojta.Bounded2 g den →
  (∀ l, ArithmeticCore.V.Vojta.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationBounds den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      Construction6.denominatorPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      BoundedFrobeniusLiftReduction p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    HasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def wittIdealToRelation : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  ArithmeticCore.V.Vojta.Bounded2 g den →
  (∀ l, ArithmeticCore.V.Vojta.Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPresentationBounds den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      CoordinateDualityTransfer p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    HasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def integralPointWittLift : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ ρ * J → (∀ l,
        ArithmeticCore.HeightElimination.logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, ArithmeticCore.HeightElimination.logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ Q ∈ ArithmeticCore.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def productChainWeightBound : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (Construction6.TruncWittPoly K n ι)) (g : Construction6.TruncWittPoly K n ι)
  (h ℓ t w v : Fin d → Construction6.TruncWittPoly K n ι), g ∈ weightAtMost p _ K 1 c →
  (∀ i, h i ∈ weightAtMost p _ K 1 c ∧ ℓ i ∈ weightAtMost p _ K 1 c ∧ t i ∈ weightAtMost p _ K 1 c ∧ w i ∈ weightAtMost p _ K 1 c ∧
    v i ∈ weightAtMost p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → Construction6.TruncWittPoly K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weightAtMost p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * weightAtMost p _ K 1 k

def smallDeterminantBasis : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, ArithmeticCore.HeightElimination.logHouse (y i) ≤ Y) →
      L + Y + C * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, ArithmeticCore.HeightElimination.logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      ArithmeticCore.HeightElimination.logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      ArithmeticCore.HeightElimination.logHouse (t b) ≤ 2 * Real.log w ∧ ArithmeticCore.HeightElimination.logHouse
          (v b i) ≤ 2 * Real.log w

def specializationHeightBound : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    ArithmeticCore.V.Vojta.Bounded2 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, ArithmeticCore.HeightElimination.logHouse (c j) ≤ L) →
    (∀ a, ArithmeticCore.HeightElimination.logHouse ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, ArithmeticCore.HeightElimination.logHouse (x l) ≤ L) →
        ArithmeticCore.HeightElimination.logHouse (evalParamsAndVars c x f) ≤ G g * L

def reducedRepresentativeExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ ArithmeticCore.HeightElimination.logHouse y ≤ ArithmeticCore.integerLogHeight m +
      G (finrank ℚ F) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F

def multiPointWittVanishing : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryGraphVariable α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, BoundedFrobeniusLiftReduction p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : CoordinateFamily p (AuxiliaryGraphVariable α β μ × Fin d) K,
      (∀ Q ∈ ArithmeticCore.null (ι := AuxiliaryGraphVariable α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => wittVariables p (fun _ : AuxiliaryGraphVariable α β μ × Fin d => n) K (l, q.2))
          (auxiliaryRelations2 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def unitAdjustmentBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ ArithmeticCore.HeightElimination.logHouse (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ ArithmeticCore.HeightElimination.logHouse (w f s i) ≤ ν) ∧
      (∀ f, ArithmeticCore.HeightElimination.logHouse (y f) ≤ ν' ∧ ArithmeticCore.HeightElimination.logHouse (g f) ≤
          N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      ArithmeticCore.HeightElimination.logHouse U ≤ N * J ∧ M ≠ 0 ∧
      ArithmeticCore.HeightElimination.logHouse M ≤ N * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
          ArithmeticCore.HeightElimination.logHouse μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + negativeLocalLogSum β a b ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) + N *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F

def degreeOneRepresentation : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : MonicEquationData γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → complexityBounded g 𝒜 →
  ∃ den cof num, ArithmeticCore.V.Vojta.Bounded2 (G g) den ∧ ArithmeticCore.V.Vojta.Bounded2 (G g) cof ∧
    (∀ l, ArithmeticCore.V.Vojta.Bounded2 (G g) (num l)) ∧ AuxiliaryPresentationCondition 𝒜 A e den cof num

def degreeOneWittMembership : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  AuxiliaryPresentationCondition 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → complexityBounded g 𝒜 →
  ArithmeticCore.V.Vojta.Bounded2 g den → ArithmeticCore.V.Vojta.Bounded2 g cof →
  (∀ l, ArithmeticCore.V.Vojta.Bounded2 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → Construction6.TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n σ)
      (R : Fin m → φ → Construction6.TruncWittPoly (PrimeCoordinates.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e →
      wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧
      ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.wittEvaluationIdentity p n c f (Q i) (R i f)) →
    ∀ (τ : AuxiliaryVariable (σ ⊕ ν) φ ⊕ ChartOutputIndex ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (AuxiliaryVariable.sideVariable f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      CoordinateDualityTransfer p _ n (specialize c' den) (fun l => specialize c' (num l)) AuxiliaryVariable.baseVariable2
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def integralLift_of_hypothesis : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → uniformPrimeSelectionBound2 G →
    integralPointWittLift G'
def productChain_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → productChainWeightBound G'
def multiPoint_of_productChain : Prop := Construction6.wittToolkit → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
    productChainWeightBound G → multiPointWittVanishing G'
def specialization_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → specializationHeightBound G'
def reducedRep_and_basis_hold : Prop := ShortFullRankVectors → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
  reducedRepresentativeExists G' ∧ smallDeterminantBasis G'
def modular_of_components : Prop := IdealLogApproximationStatement → ∀ G G', ArithmeticCore.V.Vojta.IteratedLift 1 G G' →
    integralPointWittLift G → multiPointWittVanishing G → smallDeterminantBasis G →
    specializationHeightBound G → modularMembershipToRelation G'
def wittMembership_holds : Prop := Construction6.wittToolkit → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
    wittMembershipBound G'
def wittIdeal_of_modular : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → wittMembershipBound G →
    specializationHeightBound G → modularMembershipToRelation G → wittIdealToRelation G'
def unitAdjustment_of_reducedRep : Prop := IdealLogApproximationStatement → BoundedDenominatorClearingStatement →
    ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
    reducedRepresentativeExists G → unitAdjustmentBound G'
def degreeOneRepresentation_holds : Prop := ∀ G G', ArithmeticCore.V.Vojta.Lift G G' → degreeOneRepresentation G'
def degreeOneWitt_of_specialization : Prop := Construction6.wittToolkit → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
    specializationHeightBound G → degreeOneWittMembership G'
def degreeOneTransfer_of_components : Prop := BoundedDenominatorClearingStatement → ∀ G G', ArithmeticCore.V.Vojta.Lift G G' →
    wittIdealToRelation G → unitAdjustmentBound G → degreeOneRepresentation G → degreeOneWittMembership G →
    specializationHeightBound G → ArithmeticCore.V.Vojta.QuotientHeightBound G →
        ArithmeticCore.V.Vojta.TransferCertificate.holdsForDegree G' (· = 1)

end ArithBounds.EffectiveChain
