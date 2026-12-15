/- Reading edition
Defines functorial extension models and chart realization conditions, then formulates
transfers to logarithmic presentations, height bounds, and finite coset decompositions.
-/

import P.AdditionalResults.S.SemiabelianChartsAndHeightStatements
import P.AdditionalResults.A.AbelianProjectiveTransferStatements
import P.Consequences.T.TorusExtensionsAndGroupLawStatements

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj NumberField ArithmeticResults.LogCotangent2 MvPolynomial

def SemiabelianExtensionModel : Prop :=
  ∀ (K : Ground2) [NumberField K] (G : AbelianGroupModel K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : ProjectiveGroupFunctor ρ) (X : TorusExtension T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X)), Homogeneous2 ρ ∧ (∀ j, T.degreeBound30 j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.CoordinateFamily R),
        (ψ S (X.map f P)).toMul.left = specMap2 (f : R →+* S) ≫ (ψ R P).toMul.left

def ExtensionModelFromAbelianCharts : Prop := AbelianChartsExist → SemiabelianExtensionModel

def ProjectiveChartRealization : Prop :=
  ∀ (K : Ground2) (G : AbelianGroupModel K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : ProjectiveGroupFunctor ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.CoordinateFamily R ≃+ Additive (Over.mk (specMap2 (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.CoordinateFamily R),
      (ψ S (T.map f P)).toMul.left = specMap2 (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.importedCharts (r + 1), (∀ o, c.degreeBound30 o ↔ T.degreeBound30 o) ∧
      ∀ P y, T.Has2 P y ↔ c.RepresentsPoint (ψ Algebraic2 P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
      ∀ P y, T.Has2 P y → (Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def LogPresentationFromChartInputs : Prop := SemiabelianExtensionModel → TorusExtensionModelExistence → ImportedGroupLawExistence → ProjectiveChartRealization → LogFormPresentation

def AbelianHeightBoundTransfer : Prop := LogFormPresentation → CosetOrHeightBound → HeightBoundOffInfiniteCosets

def AbelianFiniteCosetTransfer : Prop := LogFormPresentation → ArithmeticResults.LogCotangent2.LogFiniteCosetDecomposition → LogFiniteCosetDecomposition

end AbelianSetting2.AbelianGroupModel
