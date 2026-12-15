/- Reading edition
Defines derivative regularity on coordinate charts and formulates height and proximity
bounds for homogeneous polynomials and families of polynomials over number fields.
-/

module
public import P.Consequences.E.EffectiveSubgroupAndCosetBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2

def importedLogForms.HasRegularRatioDerivatives {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ∀ D : Derivation k K K, (∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) →
    ∀ b l, D (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def SinglePolynomialHeightBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
    ω.HasRegularRatioDerivatives o ξ → ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → Sized2 g θ s →
    ω.KernelSpanIsRadical ξ s → ω.HasValuationDerivativeWitness o ξ (fun _ : Unit => s) →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized2 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
        P.Has2 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logCoordinateRadical z (aeval z s) e + A g * ω.boundaryCount2 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PolynomialFamilyHeightBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
    ω.HasRegularRatioDerivatives o ξ → ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) → ω.BaseLocusCodimensionAtLeastTwo K σ →
        ω.HasValuationDerivativeWitness o ξ σ →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized2 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
        P.Has2 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A g * ω.boundaryCount2 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def placeLogHeightRatioSum {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) (V : Finset (FinitePlace F)) :
    ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (t i)) +
    ∑ w ∈ V, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (t i))

def EmptyBoundaryProximityBound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → (∀ i, aeval z (ρ i) = 0) →
      (∃ i, aeval z (σ i) ≠ 0) → ∀ V : Finset (FinitePlace F),
      placeLogHeightRatioSum e z (fun i => aeval z (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight z +
        A g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def EmptyBoundaryDerivativeRegularity : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (_ : ω.importedGroupLaw), ω.Spanning2 → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsGenericPoint2 o ξ →
      (∀ b, ω.Λ b = ∅) → ω.HasRegularRatioDerivatives o ξ

end ArithmeticResults.LogCotangent2
