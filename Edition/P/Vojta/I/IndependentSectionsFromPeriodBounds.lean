/- Reading edition
Formulates and combines weighted Witt polynomial constructions, lattice estimates and
arithmetic lifting criteria to obtain a conditional result on independent sections from
period bounds.
-/

module
public import P.Vojta.P.PeriodRepresentationReductionChain
public import P.Arithmetic.Q.QuantitativeWittRelationInputs
public import P.Arithmetic.H.HeightConductorEliminationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def IsLiftData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (JetCoeffIndex K n (α ⊕ β)), 𝒳 ≤ weightAtMost p _ K 1 k ∧ 𝒳 ≤ weightAtMost p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k, denominatorFrobeniusPower p K n den ^ E * (Q - leftVariableFrobeniusPower p K n u ^ a * B) ∈
      relationSpace p K n k (rel p K n den num) * weightAtMost p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      denominatorFrobeniusPower p K n den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ relationSpace p K n k (rel p K n den num)) * weightAtMost p _ K 1 k

def WeightedCopyFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → JetCoeffIndex K n (α ⊕ β)) (A : Fin m → JetCoeffIndex K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weightAtMost p _ K τ γ ∧ P i ∈ weightAtMost p _ K 1 k ∧ R i ∈ weightAtMost p _ K 1 k ∧ A i ∈ weightAtMost p _ K 1 k ∧
      VanishesOnGraph p K n den num (P i - leftVariableFrobeniusPower p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    VanishesOnGraph p K n den num (denominatorFrobeniusPower p K n den * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def weightedCopyAmplification : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  WeightedCopyFamily p K n den num e u τ γ κ k → IsLiftData p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure BoundedRationalSpecialization {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : onePlusLogAbsDiscriminant F ≤ ρ * J
  small : ∀ g, logHouse (c g) ≤ ρ * J
  size : ∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k
  hDenom6 : evaluationHom2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evaluationHom2 c (z ∘ .inl) den * z (.inr l) = evaluationHom2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ integerLogHeight M ≤ k * J

def hasSmallHomogeneousRelation {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, logHouse (H.coeff a) ≤ r) ∧ eval y H = 0

def AuxiliaryParameterEstimates : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def weightedCopyRelationCriterion : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      WeightedCopyFamily p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def coordinateTransferBound : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    onePlusLogAbsDiscriminant F ≤ ρ * J → (∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHouse ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (u j, i))) ^ g j) s,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def IsGrowthBound : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (JetCoeffIndex K n ι)) (g : JetCoeffIndex K n ι) (h ℓ t w v : Fin d → JetCoeffIndex K n ι), g ∈ weightAtMost p _ K 1 c →
  (∀ i, h i ∈ weightAtMost p _ K 1 c ∧ ℓ i ∈ weightAtMost p _ K 1 c ∧ t i ∈ weightAtMost p _ K 1 c ∧ w i ∈ weightAtMost p _ K 1 c ∧ v i ∈ weightAtMost p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → JetCoeffIndex K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weightAtMost p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * weightAtMost p _ K 1 k

def smallIndependentCongruentRows : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, logHouse (y i) ≤ Y) → L + Y + C * onePlusLogAbsDiscriminant F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHouse (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * onePlusLogAbsDiscriminant F ∧
      logHouse (t b) ≤ 2 * Real.log w ∧ logHouse (v b i) ≤ 2 * Real.log w

def specializationSizeBounds : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, logHouse (c g) ≤ L) →
    (∀ a, logHouse ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, logHouse (x l) ≤ L) → logHouse (evaluationHom2 c x f) ≤ N * L

def IdealLogApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * onePlusLogAbsDiscriminant F

def smallResidueRepresentative : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHouse y ≤ integerLogHeight m + C * onePlusLogAbsDiscriminant F

def SmallHeightExistence : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ logHouse (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def HouseBoundsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ onePlusLogAbsDiscriminant F ∧ ∀ x y : 𝓞 F,
  logHouse (x * y) ≤ logHouse x + logHouse y ∧ logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 ∧ logHouse (-x) = logHouse x ∧ 0 ≤ logHouse x ∧
  (y ≠ 0 → logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y) ∧ ht (x : F) ≤ logHouse x ∧
  integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouse x ∧
  (x ≠ 0 → integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, logHouse (n : 𝓞 F) = integerLogHeight n

def idealElementPlaceUpperBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (onePlusLogAbsDiscriminant F) * t w

abbrev AuxiliaryRelationVar (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def clearedSubstitution {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (AuxiliaryRelationVar α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def wittDeterminantVanishingCriterion : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, IsLiftData p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : CoordinateFamily p (AuxiliaryRelationVar α β μ × Fin d) K,
      (∀ Q ∈ null (ι := AuxiliaryRelationVar α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K (l, q.2))
          (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def LatticeConvolution : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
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

abbrev GridBoundary (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev HasTranscendenceBound (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def GridBoundary.exists_shift_large_norm_denominator {ι φ : Type} (f : φ) (s : Bool) : GridBoundary ι φ := .inr (.inl (f, if s then 1 else 0))
def GridBoundary.coordinate8 {σ ν φ : Type} (o : Option σ) : GridBoundary (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def gridCofactorSum {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : GridBoundary ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (GridBoundary.exists_shift_large_norm_denominator f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def QuotientRepresentation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : PeriodRepresentation γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (num : HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R),
    (IsUnit (evaluationHom2 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalCoeffPoly c t Θ 𝒜.W = 0 →
      let D := evaluationHom2 c t 𝒜.D
      let β := fun f => evalCoeffPoly c t Θ (𝒜.β f)
      (IsUnit (evaluationHom2 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (GridBoundary.exists_shift_large_norm_denominator f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (gridCofactorSum A x D β 2 true)) ∧
      evaluationHom2 c' x den * x (.inl none) ^ e * ∏ f, β f =
        evaluationHom2 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * gridCofactorSum A x D β 2 true ∧
      (IsUnit (evaluationHom2 c' x den) → ∀ w : HasTranscendenceBound ζ φ → R, (∀ l, evaluationHom2 c' x den * w l = evaluationHom2 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (GridBoundary.exists_shift_large_norm_denominator f s) * evalCoeffPoly c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * gridCofactorSum A x D β 2 true =
          x (.inr (.inr 0)) * (gridCofactorSum A x D β 3 false + w none * gridCofactorSum A x D β 2 true))

def linearPeriodEncodingExists : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, QuotientRepresentation 𝒜 A e den cof num

def periodWeightedCopyConstruction : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → QuotientRepresentation 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n σ) (R : Fin m → φ → JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n ζ)
      (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 → h.totalDegree ≤ e → wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.CoordDual p n c f (Q i) (R i f)) →
    ∀ (τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', WeightedCopyFamily p _ n (specialize c' den) (fun l => specialize c' (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def weightedWittVanishingReduction : Prop := HouseBoundsStatement → PrimeSelectionBoundExists → coordinateTransferBound
def wittDeterminantVanishingReduction : Prop := QuantitativeInputs → IsGrowthBound → wittDeterminantVanishingCriterion
def auxiliaryParameterReduction : Prop :=
  HouseBoundsStatement → coordinateTransferBound → wittDeterminantVanishingCriterion → smallIndependentCongruentRows → specializationSizeBounds → IdealLogApproximation → AuxiliaryParameterEstimates
def weightedCopyAmplificationReduction : Prop := QuantitativeInputs → weightedCopyAmplification
def weightedCopyRelationReduction : Prop := HouseBoundsStatement → weightedCopyAmplification → specializationSizeBounds → AuxiliaryParameterEstimates → weightedCopyRelationCriterion
def latticeConvolutionReduction : Prop := HouseBoundsStatement → IdealLogApproximation → smallResidueRepresentative → SmallHeightExistence → LatticeConvolution
def periodWeightedCopyReduction : Prop := QuantitativeInputs → specializationSizeBounds → periodWeightedCopyConstruction
def linearPeriodBoundReduction : Prop := HouseBoundsStatement → weightedCopyRelationCriterion → LatticeConvolution → linearPeriodEncodingExists → periodWeightedCopyConstruction → SmallHeightExistence →
  specializationSizeBounds → RepresentationRelationsHold (· = 1)
def integerEstimateReduction : Prop := HouseBoundsStatement → (idealElementPlaceUpperBounds → IdealLogApproximation) ∧ specializationSizeBounds ∧ SmallHeightExistence
def latticeArithmeticReduction : Prop := HouseBoundsStatement → UniformSelection.Core.latticeIndependence → smallResidueRepresentative ∧ smallIndependentCongruentRows

theorem independent_sections_of_period_inputs (jump_iterate_property : QuantitativeInputs) (main : weightedCopyAmplificationReduction) (lattice : UniformSelection.Core.latticeIndependence) (additionLawsExistIff : HouseBoundsStatement)
    (modelExists : idealElementPlaceUpperBounds) (integers : integerEstimateReduction) (transferCert : latticeArithmeticReduction) (wide : weightedWittVanishingReduction)
    (sectionFamily_exists : IsGrowthBound) (algebra : wittDeterminantVanishingReduction) (slope_one_ingredients : auxiliaryParameterReduction) (decomposition2 : weightedCopyRelationReduction) (merge : latticeConvolutionReduction)
    (jacobianMatrix : linearPeriodEncodingExists) (input : periodWeightedCopyReduction) (diagonalStep : linearPeriodBoundReduction) : TrivialCaseReduction := fun argument =>
  let ⟨hIndependent2, bound, denominator⟩ := integers additionLawsExistIff
  let ⟨residue, short⟩ := transferCert additionLawsExistIff lattice
  diagonalStep additionLawsExistIff (decomposition2 additionLawsExistIff (main jump_iterate_property) bound
      (slope_one_ingredients additionLawsExistIff (wide additionLawsExistIff argument) (algebra jump_iterate_property sectionFamily_exists) short bound (hIndependent2 modelExists)))
    (merge additionLawsExistIff (hIndependent2 modelExists) residue denominator) jacobianMatrix (input jump_iterate_property bound) denominator bound

end ArithmeticCore.V.QuotientClosure
