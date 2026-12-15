/- Reading edition
Shows that the pullback adjunction preserves multiplication of group scheme points and
constructs the corresponding multiplicative equivalence under base change.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace group_points_base_change_equiv

open scoped Obj

theorem mapPullbackAdj_homEquiv_mul {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Over X) (G : Grp (Over Y))
    (u v : (Over.map f).obj A ⟶ G.X) :
    (Over.mapPullbackAdj f).homEquiv A G.X (u * v) =
      (Over.mapPullbackAdj f).homEquiv A G.X u * (Over.mapPullbackAdj f).homEquiv A G.X v := by
  simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

end group_points_base_change_equiv

theorem group_points_base_change_equiv : BaseChangePointsEquiv := by
  intro R S _ _ e G Y y y' h
  subst h
  refine ⟨MulEquiv.symm
    { toEquiv := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom e))).homEquiv (Over.mk y) G.X
      map_mul' := fun u v => group_points_base_change_equiv.mapPullbackAdj_homEquiv_mul _ (Over.mk y) G u v }, fun P => ?_⟩
  rfl

end ArithmeticCore.AbelianHeights2.ArtinSchreier
