/- Reading edition
Defines projective fiberwise openness, multihomogeneous projective algebraic dependence
laws, affine coordinate covers with homogeneous coordinates for schemes over a field, and
a density predicate for points meeting every nonempty locally closed subset.
-/

import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace Torsion5

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVarietyArithmetic Hypotheses Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def IsLocallyOpenModuloScalars {J : Type} {ι : J → Type} (U : Set E) (g : ∀ j, E → ι j → ℂ) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u' = c • g j u) →
    ∀ N ∈ 𝓝 u, ∀ᶠ w in 𝓝 u', ∃ w' ∈ N, ∀ j, ∃ c : ℂ, g j w = c • g j w'

end

def HasMultihomogeneousRepresentation {A Ω α J κ : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (x : α → ∀ j, ι j → Ω) (y : α → κ → Ω) : Prop :=
  ∀ a₀, ∃ (p : κ → MvPolynomial (Σ j, ι j) A) (d : J →₀ ℕ),
    (∀ k, IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ e (fun s => x a₀ s.1 s.2) (p k)) ≠ 0 ∧
    ∀ a, ∃ c : Ω, (fun k => eval₂ e (fun s => x a s.1 s.2) (p k)) = c • y a

variable {K : Type} [Field K]

structure ProjectiveCoordCover (X : Over (Spec (.of K))) (ι : Type) where
  U : ι → X.left.Opens
  t : ∀ j, ι → Γ(X.left, U j)
  isAffineOpen_chart : ∀ j, IsAffineOpen (U j)
  cover : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  inf : ∀ i j, U j ⊓ U i = X.left.basicOpen (t j i)
  mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ U i →
    ⊤ ≤ P ⁻¹ᵁ U j → ev P (U j) (t j k) = ev P (U j) (t j i) * ev P (U i) (t i k)
  gen : ∀ j (s : Γ(X.left, U j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ U j →
      ev P.left (U j) s = eval₂ e (fun i => ev P.left (U j) (t j i)) p

def ProjectiveCoordCover.FieldInequalityAt {X : Over (Spec (.of K))} {ι : Type} (c : ProjectiveCoordCover X ι) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.U j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.U j) (c.t j i)

def HitsLocallyClosed {T : Scheme} {Ω : Type} [Field Ω] (S : Set (Spec (.of Ω) ⟶ T)) : Prop :=
  ∀ C V : Set T, IsClosed C → IsOpen V → (C ∩ V).Nonempty → ∃ P ∈ S, Set.range P ⊆ C ∩ V

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Torsion5
