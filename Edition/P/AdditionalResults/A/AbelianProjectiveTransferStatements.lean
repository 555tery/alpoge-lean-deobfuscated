/- Reading edition
Defines projective models, homogeneous descriptions of closed sets, and chart existence,
then formulates transfers of finite coset decompositions and height bounds.
-/

import P.AdditionalResults.A.AbelianCosetAndHeightStatements
import P.Consequences.P.ProjectiveGroupFunctorCotangentCriteria

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField ArithmeticResults.LogCotangent2 MvPolynomial

def ProjectiveGroupModel : Prop :=
  ∀ (K : Ground2) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : ProjectiveGroupFunctor ρ)
      (e : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ T.CoordinateFamily Algebraic2), Homogeneous2 ρ ∧ (∀ j, T.degreeBound30 j) ∧
      ∀ P y, T.Has2 (e (.ofMul P)) y ↔ c.RepresentsPoint P y

def ClosedSetHomogeneousCuts : Prop :=
  ∀ (K : Ground2) (A : AbelianVariety2 K) (r : ℕ) (c : A.importedCharts (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
      ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def AbelianChartsExist : Prop := ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), ∃ m, Nonempty (A.importedCharts m)

def AbelianFiniteCosetTransfer : Prop :=
  AbelianChartsExist → ProjectiveGroupModel → ClosedSetHomogeneousCuts → OrdinaryCotangentRealization → OrdinaryFiniteCosetDecomposition → LogFiniteCosetDecomposition

def AbelianHeightBoundTransfer : Prop := ProjectiveGroupModel → ClosedSetHomogeneousCuts → OrdinaryCotangentRealization → CosetOrHeightBound → HeightBoundOffInfiniteCosets

end AbelianSetting2
