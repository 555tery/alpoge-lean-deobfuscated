/- Reading edition
Defines extensions of abelian varieties by split tori and formulates logarithmic
presentations, height bounds outside infinite cosets and finite coset decompositions.
-/

import P.AdditionalResults.A.AbelianVarietyModelsAndArithmeticBounds
import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain ArithmeticResults.LogCotangent2

structure AbelianGroupModel (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : AbelianVariety2 K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  torusElement : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (specMap2 i) ⟶ X)
  baseChange6 : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (torusElement (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = specMap2 f ≫ (torusElement i u).left
  torusElementInjective : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (torusElement i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (specMap2 i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, torusElement i u = P
  exists_local_section : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace AbelianGroupModel

variable {K : Ground2} (G : AbelianGroupModel K) {m : ℕ}

abbrev RationalPoint2 : Type := Over.mk (specMap2 (algebraMap K Algebraic2)) ⟶ G.X

structure importedCharts (m : ℕ) where
  degreeBound30 : Fin m → Prop
  domain : {j // degreeBound30 j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self2 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → value2 P _ (ratio j l) = value2 P _ (ratio j i) * value2 P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (specMap2 e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      value2 P.left (domain j) s = p.eval₂ e fun i => value2 P.left _ (ratio j i)

def importedCharts.RepresentsPoint {G : AbelianGroupModel K} (c : G.importedCharts m) (P : G.RationalPoint2) (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value2 P.left _ (c.ratio j i)

noncomputable def importedCharts.boundaryLogNormSum {G : AbelianGroupModel K} (c : G.importedCharts m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.degreeBound30 o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def LogFormPresentation : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K), ∃ (r n : ℕ) (c : G.importedCharts (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : importedLogForms ρ) (H : ω.importedGroupLaw)
    (e : Additive G.RationalPoint2 ≃+ H.RationalPoint2 Algebraic2), Homogeneous2 ρ ∧ ω.Spanning2 ∧ ω.Closed2 ∧
      (∀ o, ω.Λ o = ∅ ↔ c.degreeBound30 o) ∧ (∀ P y, (e (.ofMul P)).Has2 y ↔ c.RepresentsPoint P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
        ∀ P : G.RationalPoint2, Set.range P.left ⊆ X ↔ (e (.ofMul P)).On2 σ

def HeightBoundOffInfiniteCosets : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K), ∃ (m : ℕ) (c : G.importedCharts m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : Ground2) [NumberField F], K ≤ F →
      ∀ (P : G.RationalPoint2) (z : Fin m → F), c.RepresentsPoint P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.RationalPoint2, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.boundaryLogNormSum z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LogFiniteCosetDecomposition : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.RationalPoint2, Γ.FG → ∃ s : Finset (G.RationalPoint2 × Subgroup G.RationalPoint2),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def ExistsExtensionOfTorusRank : Prop :=
  ∀ (K : Ground2) (A : AbelianVariety2 K) (t : ℕ), ∃ G : AbelianGroupModel K, G.base = A ∧ G.t = t

end AbelianGroupModel
end AbelianSetting2
