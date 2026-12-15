/- Reading edition
Constructs a split torus as the spectrum of the group algebra of a free abelian group.
Shows its points are tuples of units, then forms the product with a given base to realize
any rank t.
-/

import P.AdditionalResults.S.SemiabelianChartsAndHeightStatements
import P.AdditionalResults.A.AbelianProjectiveGroupFunctor

namespace AbelianSetting2.AbelianGroupModel

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ExistsExtensionOfTorusRank

variable {K : Ground2} (t : ℕ)

abbrev FreeCharLattice : Type := Abelianization (FreeGroup (Fin t))

abbrev splitTorus2 (K : Ground2) : Over (Spec (.of K)) :=
  (Spec (.of (MonoidAlgebra K (FreeCharLattice t)))).asOver (Spec (.of K))

def unitsEquivCharHom (R : Type) [CommRing R] : (Fin t → Rˣ) ≃* (FreeCharLattice t →* R) where
  toFun u := (Units.coeHom R).comp (Abelianization.lift (FreeGroup.lift u))
  invFun φ j := φ.toHomUnits (Abelianization.of (FreeGroup.of j))
  left_inv u := funext fun j => Units.ext (by simp)
  right_inv φ := by
    ext
    simp
  map_mul' u v := by
    ext
    simp

def torusEvalHom {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) : MonoidAlgebra K (FreeCharLattice t) →+* R :=
  MonoidAlgebra.liftNCRingHom i (unitsEquivCharHom t R u) fun _ _ => Commute.all _ _

theorem torusEvalHom_comp {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ) :
    torusEvalHom t (f.comp i) (fun j => Units.map (f : R →* S) (u j)) = f.comp (torusEvalHom t i u) := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) fun m => ?_
  · simp [torusEvalHom]
  · have h : unitsEquivCharHom t S (fun j => Units.map (f : R →* S) (u j)) = (f : R →* S).comp (unitsEquivCharHom t R u) := by
      ext
      simp [unitsEquivCharHom]
    simp [torusEvalHom, h]

def torusPointsEquiv {R : Type} [CommRing R] (i : K →+* R) : (Fin t → Rˣ) ≃* (Over.mk (specMap2 i) ⟶ splitTorus2 t K) :=
  letI := i.toAlgebra
  (unitsEquivCharHom t R).trans ((MonoidAlgebra.liftMulEquiv (R := K) (M := FreeCharLattice t) (A := R)).trans Spec.mapMulEquiv)

theorem torusPointEquiv_left {R : Type} [CommRing R] (i : K →+* R) (u : Fin t → Rˣ) :
    (torusPointsEquiv t i u).left = Spec.map (CommRingCat.ofHom (torusEvalHom t i u)) := by
  letI := i.toAlgebra
  have h : (torusPointsEquiv t i u).left = Spec.map (CommRingCat.ofHom
      (MonoidAlgebra.lift K R (FreeCharLattice t) (unitsEquivCharHom t R u)).toRingHom) := rfl
  rw [h]
  congr 2

section Product

variable {Y M N : Over (Spec (.of K))} [MonObj M] [MonObj N]

def prodHomMulEquiv : (Y ⟶ M ⊗ N) ≃* (Y ⟶ M) × (Y ⟶ N) where
  toFun P := (P ≫ fst M N, P ≫ snd M N)
  invFun Q := lift Q.1 Q.2
  left_inv P := by simp
  right_inv Q := by simp
  map_mul' P Q := Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _)

end Product

variable (A : AbelianVariety2 K)

def torusProduct : AbelianGroupModel K where
  toGrp := A.toGrp ⊗ Grp.mk (splitTorus2 t K)
  comm := inferInstanceAs (IsCommMonObj (A.X ⊗ splitTorus2 t K))
  base := A
  proj := fst _ _
  t := t
  torusElement i := prodHomMulEquiv.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp (torusPointsEquiv t i).toMonoidHom)
  baseChange6 {R S} _ _ i f u := by
    let h : Over.mk (specMap2 (f.comp i)) ⟶ Over.mk (specMap2 i) := Over.homMk (specMap2 f)
      (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom f)).symm
    have hτ : h ≫ torusPointsEquiv t i u = torusPointsEquiv t (f.comp i) fun j => Units.map (f : R →* S) (u j) := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, torusPointEquiv_left, torusPointEquiv_left, torusEvalHom_comp]
      exact (Spec.map_comp (CommRingCat.ofHom (torusEvalHom t i u)) (CommRingCat.ofHom f)).symm
    have key : h ≫ lift (1 : Over.mk (specMap2 i) ⟶ A.X) (torusPointsEquiv t i u) =
        lift (1 : Over.mk (specMap2 (f.comp i)) ⟶ A.X) (torusPointsEquiv t (f.comp i) fun j => Units.map (f : R →* S) (u j)) := by
      rw [comp_lift, MonObj.comp_one, hτ]
    have := congrArg CommaMorphism.left key
    exact this.symm
  torusElementInjective i _ _ hab := (torusPointsEquiv t i).injective (congrArg Prod.snd (prodHomMulEquiv.symm.injective hab))
  exact i P := by
    constructor
    · intro hP
      refine ⟨(torusPointsEquiv t i).symm (P ≫ snd _ _), ?_⟩
      apply prodHomMulEquiv.injective
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, MonoidHom.inr_apply,
        MulEquiv.apply_symm_apply]
      exact Prod.ext hP.symm rfl
    · rintro ⟨u, rfl⟩
      exact congrArg Prod.fst (prodHomMulEquiv.apply_symm_apply ((1 : _ ⟶ A.X), torusPointsEquiv t i u))
  exists_local_section x := ⟨⊤, (⊤ : A.X.left.Opens).ι ≫ (lift (𝟙 A.X) (toUnit A.X ≫ η[splitTorus2 t K])).left, trivial, by
    change _ ≫ _ ≫ (fst A.X (splitTorus2 t K)).left = _
    rw [← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩

end ExistsExtensionOfTorusRank

open ExistsExtensionOfTorusRank in
theorem exists_extension_with_torus : ExistsExtensionOfTorusRank := fun _ A t => ⟨torusProduct t A, rfl, rfl⟩

end

end AbelianSetting2.AbelianGroupModel
