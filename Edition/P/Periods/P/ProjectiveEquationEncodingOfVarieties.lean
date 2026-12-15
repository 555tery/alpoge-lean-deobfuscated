/- Reading edition
Defines an encoding of an abelian variety by algebraic origin coordinates and homogeneous
equations cutting out its points in a chart, together with bounded dimension and good
reduction conditions.
-/

import P.Periods.A.AbelianVarietyRigidityFromCoordinates

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open NumberField IntermediateField

abbrev PeriodPolynomialCode : Type := List AlgebraicClosureRat × List (List (AlgebraicClosureRat × List ℕ))

def EncodesVariety {K : AlgebraicIntermediateField2} (x : PeriodPolynomialCode) (A : AbelianVariety5 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : importedCharts A.X (Fin x.1.length), c.HasChartCoordinates (0 : GeometricPoints2 A).toSchemeHom x.1.get ∧
    ∀ y : Fin x.1.length → AlgebraicClosureRat, (∃ P : GeometricPoints2 A, c.HasChartCoordinates P.toSchemeHom y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def HasBoundedReduction (b n : ℕ) {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) : Prop :=
  dimension6 A ≤ b ∧ ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 A w

end Reduction24
