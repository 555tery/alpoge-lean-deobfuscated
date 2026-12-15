/- Reading edition
Defines good reduction of an abelian variety at a place via a proper smooth geometrically
connected group model and states the criterion equating it with an intrinsic good
reduction notion.
-/

import P.Periods.P.ProperModelsAndGoodReduction

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField CategoryTheory AlgebraicGeometry

def HasAbelianSchemeModel {K : ComplexSubfield} [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (valuationSubringOfPlace w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap2 (valuationSubringOfPlace w).subtype)).mapGrp.obj G)

def GoodReductionIffSmoothModel : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K), GoodReduction3 A w ↔ HasAbelianSchemeModel A w

end PeriodLatticeRealization
