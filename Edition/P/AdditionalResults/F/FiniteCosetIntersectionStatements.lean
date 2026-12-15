/- Reading edition
Formulates finite coset decompositions for intersections of closed subsets with finite
rank subgroups of abelian and semiabelian varieties, including the semiabelian torsion
case.
-/

import P.AdditionalResults.S.SemiabelianChartsAndHeightStatements

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField

def finiteCosetIntersection : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.RationalPoint2 (algebraMap K Algebraic2)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.RationalPoint2 (algebraMap K Algebraic2) × Subgroup (A.RationalPoint2 (algebraMap K Algebraic2))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace AbelianGroupModel

def finiteCosetIntersection : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.RationalPoint2, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.RationalPoint2 × Subgroup G.RationalPoint2), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def TorsionClosedFinite : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.RationalPoint2 × Subgroup G.RationalPoint2),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end AbelianGroupModel
end AbelianSetting2
