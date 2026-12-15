/- Reading edition
Defines abelian varieties as proper geometrically integral group schemes, establishes
commutativity, and introduces geometric points, their automorphism relation and inclusions
of fixing groups.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic

open CategoryTheory AlgebraicGeometry MonObj

structure AbelianVariety3 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety3.grp AbelianVariety3.proper AbelianVariety3.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AbelianVariety3 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev AbelianVariety3.PointsOverEmbedding (A : AbelianVariety3 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def HasLabelSymmetry {A : AbelianVariety3 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.PointsOverEmbedding i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def upper_companion {k M : ComplexSubfield} (h : k ≤ M) : absoluteGaloisGroup M →* absoluteGaloisGroup k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end AbelianVarietyArithmetic
