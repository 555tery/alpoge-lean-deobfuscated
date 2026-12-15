/- Reading edition
Constructs a local ring model at a special fiber point of a flat scheme using the function
field of its geometrically integral generic fiber.
-/

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {ι : Type} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

variable [IsDiscreteValuationRing O] {X : Over (Spec (.of K))} {T : Over (Spec (.of O))}
    {t : X.left ⟶ T.left}

private theorem fraction_field_localization_at_prime {π : O} (hπ : Irreducible π) : IsLocalization.Away π K := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (S := K) (M := Submonoid.powers π)
    (nonZeroDivisors O)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hπ.ne_zero) fun n hn => ?_).2 inferInstance
  obtain ⟨k, u, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hn) hπ
  exact ⟨π ^ k, ⟨k, rfl⟩, by simp⟩

private theorem isOpenImmersion_specMap_subtype : IsOpenImmersion (specMap4 O.subtype) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have := fraction_field_localization_at_prime hπ
  exact IsOpenImmersion.of_isLocalization (S := K) π

theorem isOpenImmersion_of_isPullback (h : IsPullback t X.hom T.hom (specMap4 O.subtype)) :
    IsOpenImmersion t :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip isOpenImmersion_specMap_subtype

omit [IsDiscreteValuationRing O] in
theorem isIntegral_and_isDominant [Flat T.hom] [IsIntegral X.left] (h : IsPullback t X.hom T.hom
    (specMap4 O.subtype)) :
    IsIntegral T.left ∧ IsDominant t := by
  have : IsDominant (specMap4 O.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 O.subtype_injective).trans_le bot_le)⟩
  have : IsSchemeTheoreticallyDominant (specMap4 O.subtype) := .of_isDominant _
  have : IsSchemeTheoreticallyDominant t := .of_isPullback h.flip
  have : QuasiCompact t := MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip inferInstance
  have : IsReduced T.left := IsSchemeTheoreticallyDominant.isReduced t
  have : IrreducibleSpace T.left := by
    have := ((IrreducibleSpace.isIrreducible_univ X.left).image t t.continuous.continuousOn).closure
    rw [Set.image_univ, t.denseRange.closure_range] at this
    exact { isPreirreducible_univ := this.2, toNonempty := ⟨this.1.some⟩ }
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance⟩

private theorem countable_fraction_field_finite_type (B F : Type) [CommRing B] [IsDomain B] [Field F]
    [Algebra K B]
    [Algebra.FiniteType K B] [Algebra B F] [IsFractionRing B F] : Countable F := by
  have : Countable AlgebraicClosureRat := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgebraicClosureRat).mono fun x _ =>
    (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)
  obtain ⟨n, p, hp⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType K B)
  have : Countable (MvPolynomial (Fin n) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
  have := hp.countable
  exact Function.Surjective.countable (f := fun q : B × B =>
    algebraMap _ F q.1 / algebraMap _ _ q.2) fun z =>
    let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := B) z; ⟨(a, b), c⟩

private theorem isDomain_tensor_fractionField (B F : Type) [CommRing B] [Field F] [Algebra K B]
    [Algebra B F]
    [Algebra K F] [IsScalarTower K B F] [IsFractionRing B F] [IsDomain (B ⊗[K] AlgebraicClosureRat)] :
      IsDomain (F ⊗[K] AlgebraicClosureRat) := by
  let _ : Algebra (B ⊗[K] AlgebraicClosureRat) (F ⊗[K] AlgebraicClosureRat) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K B F)
      (AlgHom.id K AlgebraicClosureRat)).toRingHom.toAlgebra
  have : IsScalarTower B (B ⊗[K] AlgebraicClosureRat) (F ⊗[K] AlgebraicClosureRat) := .of_algebraMap_eq fun _ => rfl
  have := IsLocalization.tensorProduct_tensorProduct K AlgebraicClosureRat (nonZeroDivisors B) F
    (RingHom.ext fun z => by
    simp [RingHom.algebraMap_toAlgebra])
  have : Nontrivial B := (algebraMap B F).domain_nontrivial
  refine IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Algebra.algebraMapSubmonoid (B ⊗[K] AlgebraicClosureRat) (nonZeroDivisors B)) _ ?_
  rintro _ ⟨b, hb, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hb ?_
  exact Algebra.TensorProduct.includeLeft_injective (R := K) (S := K) (A := B) (B := AlgebraicClosureRat)
    (algebraMap K AlgebraicClosureRat).injective
    (h.trans (map_zero _).symm)

private theorem functionField_properties [LocallyOfFiniteType X.hom] [GeometricallyIntegral X.hom]
    [IsIntegral X.left] :
    ∃ _ : Algebra K X.left.functionField, Countable X.left.functionField ∧
      IsDomain (X.left.functionField ⊗[K] AlgebraicClosureRat) ∧
      X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom = specMap4
        (algebraMap K X.left.functionField) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X.left)) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, x⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.left U hU
  obtain ⟨b, hb⟩ := Spec.map_surjective (hU.fromSpec ≫ X.hom)
  let _ : Algebra K Γ(X.left, U) := b.hom.toAlgebra
  let _ : Algebra K X.left.functionField :=
    ((algebraMap Γ(X.left, U) X.left.functionField).comp b.hom).toAlgebra
  have : IsScalarTower K Γ(X.left, U) X.left.functionField := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType K Γ(X.left, U) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := b)).1 (hb ▸ inferInstance)
  have : IsLocallyNoetherian (pullback X.hom (specMap4 (algebraMap K AlgebraicClosureRat))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  have : IsIntegral (pullback X.hom (specMap4 (algebraMap K AlgebraicClosureRat))) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)
  have : Nontrivial (Γ(X.left, U) ⊗[K] AlgebraicClosureRat) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K _ AlgebraicClosureRat
      (algebraMap K AlgebraicClosureRat).injective
  have : IsDomain (Γ(X.left, U) ⊗[K] AlgebraicClosureRat) :=
    (affine_isIntegral_iff (.of (Γ(X.left, U) ⊗[K] AlgebraicClosureRat))).1 (isIntegral_of_isOpenImmersion
      (Y := pullback X.hom (specMap4 (algebraMap K AlgebraicClosureRat))) ((pullbackSpecIso K Γ(X.left,
        U) AlgebraicClosureRat).inv ≫
        pullback.map _ _ _ _ hU.fromSpec (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hb) (by simp)))
  refine ⟨inferInstance, countable_fraction_field_finite_type (K := K) Γ(X.left, U) _,
    isDomain_tensor_fractionField Γ(X.left, U) _, ?_⟩
  rw [← hU.fromSpecStalk_eq_fromSpecStalk x]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb.symm).trans (Spec.map_comp _ _).symm)

private theorem dominant_from_generic_stalk (W : Scheme.{0}) [IsIntegral W] :
    IsDominant (W.fromSpecStalk (genericPoint W)) := by
  refine ⟨Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))⟩
  rintro _ rfl
  exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩

theorem exists_dominant_point_outside [Flat T.hom] [LocallyOfFiniteType T.hom] [GeometricallyIntegral X.hom]
    (h : IsPullback t X.hom T.hom (specMap4 O.subtype)) {y : T.left} (hy : y ∉ Set.range t) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Countable F) (_ : IsDomain (F ⊗[K] AlgebraicClosureRat))
      (R : Subring F)
      (_ : IsLocalRing R) (e : T.left.presheaf.stalk y ≅ .of R)
        (η : specOver4 (algebraMap K F) ⟶ X),
      R.comap (algebraMap K F) = O.toSubring ∧ IsDominant η.left ∧
        specMap4 R.subtype ≫ Spec.map e.hom ≫ T.left.fromSpecStalk y = η.left ≫ t := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : LocallyOfFiniteType X.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h ‹_›
  obtain ⟨_, _⟩ := isIntegral_and_isDominant h
  obtain ⟨_, hXSpec, dom, ha⟩ := functionField_properties (X := X)
  have := dominant_from_generic_stalk X.left
  have sp : t (genericPoint X.left) ⤳ y := by
    have := ((genericPoint_spec X.left).image t.continuous)
    rw [Set.image_univ, t.denseRange.closure_range] at this
    exact this.specializes trivial
  let φ := T.left.presheaf.stalkSpecializes sp ≫ t.stalkMap (genericPoint X.left)
  have hφ : Spec.map φ ≫ T.left.fromSpecStalk y = X.left.fromSpecStalk _ ≫ t := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  clear_value φ
  have inj : Function.Injective φ.hom := by
    have d : DenseRange (Spec.map φ) := by
      have : IsDominant (Spec.map φ ≫ T.left.fromSpecStalk y) := hφ ▸ inferInstance
      refine (T.left.fromSpecStalk y).isEmbedding.isInducing.dense_iff.2 fun x => ?_
      rw [← Set.range_comp]
      exact this.denseRange _
    rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).1 d
  let e : T.left.presheaf.stalk y ≃+* φ.hom.range :=
    RingEquiv.ofBijective φ.hom.rangeRestrict ⟨fun _ _ z => inj (congrArg Subtype.val z),
      φ.hom.rangeRestrict_surjective⟩
  obtain ⟨b, hb⟩ := Spec.map_surjective (T.left.fromSpecStalk y ≫ T.hom)
  have comm (z : O) : φ (b z) = algebraMap K X.left.functionField z := by
    have : Spec.map (b ≫ φ) = Spec.map (CommRingCat.ofHom O.subtype ≫ CommRingCat.ofHom
      (algebraMap K X.left.functionField)) := by
      rw [Spec.map_comp, Spec.map_comp, hb, reassoc_of% hφ, h.w]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha)
    exact congr($(Spec.map_injective this) z)
  refine ⟨X.left.functionField, inferInstance, ‹_›, hXSpec, dom, φ.hom.range, e.isLocalRing,
    e.toCommRingCatIso,
    Over.homMk (V := X) (X.left.fromSpecStalk _) (by exact ha), ?_, ‹_›, ?_⟩
  · refine le_antisymm ?_ fun z hz => ⟨_, comm ⟨z, hz⟩⟩
    rintro z ⟨s, hs⟩
    by_contra hz
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have := fraction_field_localization_at_prime hπ
    have hw := (O.mem_or_inv_mem z).resolve_left hz
    have z0 : z ≠ 0 := fun e => hz (e ▸ O.zero_mem)
    have u : IsUnit (b.hom ⟨_, hw⟩) := IsUnit.of_mul_eq_one s (inj (by
      rw [map_mul, hs, map_one]
      exact (congrArg (· * _) (comm ⟨_, hw⟩)).trans (by simp [z0])))
    have d : π ∣ ⟨_, hw⟩ := by
      rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
      rintro ⟨v, hvEq⟩
      have : z = (v⁻¹ : Oˣ).1 := by
        have := congrArg O.subtype v.mul_inv
        rw [map_mul, hvEq, map_one] at this
        exact (inv_mul_eq_one₀ z0).1 this
      exact hz (this ▸ (v⁻¹ : Oˣ).1.2)
    have u' : IsUnit (b.hom π) := isUnit_of_dvd_unit (map_dvd b.hom d) u
    have w : T.left.fromSpecStalk y ≫ T.hom = specMap4 (IsLocalization.Away.lift (S := K) π u') ≫
      specMap4 O.subtype := by
      rw [← hb, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsLocalization.Away.lift_comp π u').symm)
    refine hy ⟨h.lift _ _ w (IsLocalRing.closedPoint _), ?_⟩
    exact ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($(h.lift_fst _ _ w) _)).trans
      Scheme.fromSpecStalk_closedPoint
  · rw [← Category.assoc, ← Spec.map_comp]
    exact hφ

end Reduction24
