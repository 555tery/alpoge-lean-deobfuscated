/- Reading edition
Defines quantitative hypotheses linking Witt membership, vanishing, small homogeneous
relations and number field height estimates, together with implications leading to degree
one height algebraicity.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)
variable (G : ℕ → ℕ)

def periodRepresentationBound (g : ℕ) {γ ι ζ φ : Type} (𝒜 : PeriodRepresentation γ ι ζ φ) : Prop :=
  Bounded2 g 𝒜.D ∧ UnivariateCoefficientBound g 𝒜.W ∧ (∀ f i, UnivariateCoefficientBound g (𝒜.z f i)) ∧ ∀ f, UnivariateCoefficientBound g (𝒜.β f)

def PeriodSmallAuxPolynomialBound {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
      HasBoundedRelation e (r * J) fun l => t (.inl l)

def PeriodTransferForDegrees (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I →
    𝒜.HasBoundedCoordDualDecomposition I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ PeriodSmallAuxPolynomialBound 𝒜 I d e δ C r ρ

def WeightedCopyAuxiliarySubspaceBound : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  WeightedCopyFamily p K n den num e u τ γ κ k → IsLiftData p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def HomogeneousRelationOfWeightedSubspaces : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def weightedCopiesToRelation : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
  (∀ l, Bounded2 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def wittEvaluationVanishing : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    onePlusLogAbsDiscriminant F ≤ ρ * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def WeightedSpanRecursionBound : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (JetCoeffIndex K n ι)) (g : JetCoeffIndex K n ι) (h ℓ t w v : Fin d → JetCoeffIndex K n ι), g ∈ weightAtMost p _ K 1 c →
  (∀ i, h i ∈ weightAtMost p _ K 1 c ∧ ℓ i ∈ weightAtMost p _ K 1 c ∧ t i ∈ weightAtMost p _ K 1 c ∧ w i ∈ weightAtMost p _ K 1 c ∧ v i ∈ weightAtMost p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → JetCoeffIndex K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weightAtMost p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * weightAtMost p _ K 1 k

def smallIndependentRowsBound : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, logHouse (y i) ≤ Y) → L + Y + C * onePlusLogAbsDiscriminant F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * onePlusLogAbsDiscriminant F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def SpecializationDegreeAndLogHouseBounds : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), Bounded2 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, logHouse (c j) ≤ L) →
    (∀ a, logHouse ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, logHouse (x l) ≤ L) → logHouse (evaluationHom2 c x f) ≤ G g * L

def ReducedRepresentativeLogHouseBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHouse y ≤ integerLogHeight m + G (finrank ℚ F) * onePlusLogAbsDiscriminant F

def WittDeterminantCoeffZeroVanishing : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, IsLiftData p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : CoordinateFamily p (AuxiliaryRelationVar α β μ × Fin d) K,
      (∀ Q ∈ null (ι := AuxiliaryRelationVar α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K (l, q.2))
          (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def AuxiliaryLinearCombinationNormBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ), card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), onePlusLogAbsDiscriminant F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHouse U ≤ N * J ∧ M ≠ 0 ∧
      logHouse M ≤ N * onePlusLogAbsDiscriminant F ∧ logHouse μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + negativeLocalLogSum β a b ≤ integerLogHeight (Algebra.norm ℤ U) + N * onePlusLogAbsDiscriminant F

def LinearPeriodPolynomialEncodingBound : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 →
  ∃ den cof num, Bounded2 (G g) den ∧ Bounded2 (G g) cof ∧ (∀ l, Bounded2 (G g) (num l)) ∧ QuotientRepresentation 𝒜 A e den cof num

def LinearPeriodWeightedCopyBound : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → QuotientRepresentation 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → periodRepresentationBound g 𝒜 → Bounded2 g den → Bounded2 g cof →
  (∀ l, Bounded2 g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n σ) (R : Fin m → φ → JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e → wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.CoordDual p n c f (Q i) (R i f)) →
    ∀ (τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, WeightedCopyFamily p _ n (specialize c' den) (fun l => specialize c' (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def relationToWittVanishing : Prop := ∀ G G', Lift G G' → EffectivePrimeSelectionBound G → wittEvaluationVanishing G'
def liftedProductChainWeightBound : Prop := ∀ G G', Lift G G' → WeightedSpanRecursionBound G'
def productChainToMultipointVanishing : Prop := QuantitativeInputs → ∀ G G', Lift G G' → WeightedSpanRecursionBound G → WittDeterminantCoeffZeroVanishing G'
def liftedSpecializationHeightBound : Prop := ∀ G G', Lift G G' → SpecializationDegreeAndLogHouseBounds G'
def latticeToResiduesAndSmallRows : Prop := UniformSelection.Core.latticeIndependence → ∀ G G', Lift G G' →
  ReducedRepresentativeLogHouseBound G' ∧ smallIndependentRowsBound G'
def vanishingToModularRelation : Prop := IdealLogApproximation → ∀ G G', IteratedLift 1 G G' → wittEvaluationVanishing G → WittDeterminantCoeffZeroVanishing G →
  smallIndependentRowsBound G → SpecializationDegreeAndLogHouseBounds G → HomogeneousRelationOfWeightedSubspaces G'
def quantitativeWittMembershipBound : Prop := QuantitativeInputs → ∀ G G', Lift G G' → WeightedCopyAuxiliarySubspaceBound G'
def WeightedCopiesToRelationOfBounds : Prop := ∀ G G', Lift G G' → WeightedCopyAuxiliarySubspaceBound G → SpecializationDegreeAndLogHouseBounds G → HomogeneousRelationOfWeightedSubspaces G →
  weightedCopiesToRelation G'
def residueToUnitAdjustment : Prop := IdealLogApproximation → SmallHeightExistence → ∀ G G', Lift G G' → ReducedRepresentativeLogHouseBound G → AuxiliaryLinearCombinationNormBound G'
def DegreeOneQuotientStep : Prop := ∀ G G', Lift G G' → LinearPeriodPolynomialEncodingBound G'
def specializationToDegreeOneMembership : Prop := QuantitativeInputs → ∀ G G', Lift G G' → SpecializationDegreeAndLogHouseBounds G → LinearPeriodWeightedCopyBound G'
def DegreeOneTransferOfAuxiliaryBounds : Prop := SmallHeightExistence → ∀ G G', Lift G G' → weightedCopiesToRelation G → AuxiliaryLinearCombinationNormBound G →
  LinearPeriodPolynomialEncodingBound G → LinearPeriodWeightedCopyBound G → SpecializationDegreeAndLogHouseBounds G → QuotientHeightBound G → PeriodTransferForDegrees G' (· = 1)

end ArithmeticCore.V.Vojta.TransferCertificate
