/- Reading edition
Defines finite coset covers for points of bounded boundary count and for points with a
rational nonzero multiple in the boundary-free case, together with reductions to height
bounds.
-/

module
public import P.Consequences.C.CosetHeightBoundWithoutBoundary

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

def BoundedBoundaryCosetCover (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).On2 σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.RationalPoint2 E),
          P.Has2 (fun l => algebraMap F E (z l)) → P.On2 σ → ω.boundaryCount2 z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def BoundaryFreeDivisionCosetCover (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → DataOfSize2 g θ ρ ω → G.LawsOfSize2 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint2 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).On2 σ) ∧ ∀ (P : G.RationalPoint2 E) (n : ℕ) (z : Fin (r + 1) → F), P.On2 σ → n ≠ 0 →
          (n • P).Has2 (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def BoundaryCoverFromHeightBound : Prop := ∀ G G', IteratedLift 1 G G' → importedCosetListWith G (growthValue G) →
    BoundedBoundaryCosetCover G'

def DivisionCoverFromHeightBound : Prop := ∀ G G', IteratedLift 1 G G' → BoundaryFreeCosetHeightBound G →
    BoundaryFreeDivisionCosetCover G'

end ArithmeticResults.LogCotangent2
