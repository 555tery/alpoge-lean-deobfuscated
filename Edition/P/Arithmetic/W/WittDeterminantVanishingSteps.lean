/- Reading edition
Defines the stacked Witt relation family, Frobenius-lifted coordinate products and the
staged vanishing statements, then assembles these steps into the Witt determinant
vanishing reduction.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def stackedRelationFamily (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    CoordinateFamily p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K (l, q.2))
    (clearedSubstitution (den q.2) (num q.2) e u a E mon q.1)

def stageFactor (G : ℕ → ℕ) : ℕ → Unit → JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) := fun j _ =>
  (∏ i, wittFrobeniusSubstitution p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def scaledGermValuation (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d)) :=
  null (ι := AuxiliaryRelationVar α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (stackedRelationFamily p K n den num e u a E mon) (fun q => τ q.1) γ (stageFactor p K n G) j

def auxVariableFrobenius (j : Fin 4) (i : Fin d) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  wittFrobeniusSubstitution p _ K (X ((.inr (.inl j) : AuxiliaryRelationVar α β μ), i))

def copyDenominatorFrobenius (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) K ((.inl (.inl l) : AuxiliaryRelationVar α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def copyFormFrobenius (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  wittFrobeniusSubstitution p _ K (rename (fun s => ((.inl (.inl (e s)) : AuxiliaryRelationVar α β μ), i)) h)

def denominatorProductPower (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  ∏ i, (auxVariableFrobenius (β := β) (μ := μ) p K n 1 i * copyDenominatorFrobenius (β := β) (μ := μ) p K n den i) ^ E

def formCoeffCombination [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inr (b, j, true))) : AuxiliaryRelationVar α β μ), i))

def vanishingTargetProduct [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : JetCoeffIndex K n (AuxiliaryRelationVar α β μ × Fin d) :=
  denominatorProductPower (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (formCoeffCombination (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, auxVariableFrobenius (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def ConstCoeffPowInRelationSpace : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ relationSpace p K n k r

def BasicRelationMemberships : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    auxVariableFrobenius (β := β) (μ := μ) p K n 1 i - auxVariableFrobenius (β := β) (μ := μ) p K n 0 i * copyDenominatorFrobenius (β := β) (μ := μ) p K n den i ∈
        relationSpace p K n k (stackedRelationFamily p K n den num e u a E mon) ∧
    auxVariableFrobenius (β := β) (μ := μ) p K n 2 i -
        wittFrobeniusSubstitution p _ K (X ((.inl (.inl u) : AuxiliaryRelationVar α β μ), i)) ^ a * auxVariableFrobenius (β := β) (μ := μ) p K n 1 i ^ E ∈
        relationSpace p K n k (stackedRelationFamily p K n den num e u a E mon) ∧
    (∀ b j, wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inr (b, j, true))) : AuxiliaryRelationVar α β μ), i)) -
        (wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inl b)) : AuxiliaryRelationVar α β μ), i)) *
            copyFormFrobenius (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          auxVariableFrobenius (β := β) (μ := μ) p K n 3 i * wittFrobeniusSubstitution p _ K (X ((.inr (.inr (.inr (b, j, false))) : AuxiliaryRelationVar α β μ), i))) ∈
        relationSpace p K n k (stackedRelationFamily p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (relationSpace p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : AuxiliaryRelationVar α β μ), i))).toLinearMap ≤
      relationSpace p K n k (stackedRelationFamily p K n den num e u a E mon)

def InitialStageMembership : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : AuxiliaryRelationVar α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, IsLiftData p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      denominatorProductPower (β := β) (μ := μ) p K n den E * ∏ i, copyFormFrobenius (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (scaledGermValuation p K n k' den num e u a E mon τ γ G 1 ⊔ relationSpace p K n k' (stackedRelationFamily p K n den num e u a E mon)) *
          weightAtMost p _ K 1 c₁

def DescentStageMembership : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : AuxiliaryRelationVar α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    denominatorProductPower (β := β) (μ := μ) p K n den E * ∏ i, copyFormFrobenius (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (scaledGermValuation p K n k' den num e u a E mon τ γ G 1 ⊔ relationSpace p K n k' (stackedRelationFamily p K n den num e u a E mon)) *
        weightAtMost p _ K 1 c₁ →
    ∀ b : Fin d → μ, vanishingTargetProduct (β := β) p K n den mon h a' E G b ∈ scaledGermValuation p K n k' den num e u a E mon τ γ G (d + 1)

def NonvanishingProductSelection : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : CoordinateFamily p (AuxiliaryRelationVar α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (vanishingTargetProduct (β := β) p K n den mon h a' E G b) ≠ 0

def BasicRelationsFromConstCoeff : Prop := QuantitativeInputs → ConstCoeffPowInRelationSpace → BasicRelationMemberships
def InitialStageFromBasicRelations : Prop := QuantitativeInputs → BasicRelationMemberships → InitialStageMembership
def DescentFromProductChain : Prop := IsGrowthBound → BasicRelationMemberships → DescentStageMembership

theorem witt_determinant_vanishing_reduction_of_steps (hPlaceBound4 : ConstCoeffPowInRelationSpace) (placeEmbedding : BasicRelationsFromConstCoeff) (one : InitialStageFromBasicRelations)
    (descend : DescentFromProductChain) (last : NonvanishingProductSelection) : wittDeterminantVanishingReduction := by
  intro jump_iterate_property construction d N n k a a' κ E hn
  have hb := placeEmbedding jump_iterate_property hPlaceBound4
  obtain ⟨c₁, hc₁⟩ := one jump_iterate_property hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend construction hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hMon hsurj hτ hs hVanish2 hGamma
    hγ x hx => ?_⟩
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ hVanish2 hGamma
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn hMon hsurj hh hNonzero
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden hMon hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end ArithmeticCore.Variants2.PeriodBounds.wittDeterminantVanishingCriterion
