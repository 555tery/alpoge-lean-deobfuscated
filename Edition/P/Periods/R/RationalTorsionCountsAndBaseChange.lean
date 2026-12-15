/- Reading edition
Descends Galois-fixed geometric points, computes geometric torsion cardinalities, realizes
full rational torsion over number fields and transfers torsion bounds through base change.
-/

import P.Periods.B.BlockThetaProductsAndTorsionBounds
import P.Periods.T.ThetaHeightBoundsAndLatticeRealization

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6
namespace Reduction24

open IntermediateField CategoryTheory AlgebraicGeometry Limits

def GaloisFixedPointDescent : Prop :=
  ∀ (K : AlgebraicIntermediateField2) (A : AbelianVariety5 K) (P : GeometricPoints2 A), (∀ s : absoluteFixingGroup2 K,
  s • P = P) →
  ∃ Q : Points4 A (RingHom.id K), Points4.mapPoints A (algebraMap K AlgebraicClosureRat) rfl Q = P

def FullRationalTorsionExistence : Prop :=
  ∀ g n : ℕ, n ≠ 0 → ∃ (K : AlgebraicIntermediateField2) (_ : NumberField K) (A : AbelianVariety5 K),
  dimension6 A = g ∧
  {P : Points4 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

theorem galois_fixed_point_descent : GaloisFixedPointDescent := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgebraicClosureRat)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top
    (P.toSchemeHom x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.toSchemeHom (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.toSchemeHom := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgebraicClosureRat) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.toOverHom)
  have mem (z : R) : a z ∈ K := mem_of_fixed_by_absolute_fixing_group K fun s => by
    have k : specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ P.toSchemeHom = P.toSchemeHom :=
      congrArg Points4.toSchemeHom (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of AlgebraicClosureRat => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), Points4.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of AlgebraicClosureRat => f y) hab)))
  · change specMap4 (algebraMap K AlgebraicClosureRat) ≫ Spec.map c ≫ j = P.toSchemeHom
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : AbelianVariety5 K)
    (i : L →+* R)

noncomputable def baseChange8 : AbelianVariety5 L where
  X := (Over.pullback (specMap4 j)).obj A.X
  grp := ((Over.pullback (specMap4 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specMap4 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specMap4 j)))

theorem exists_base_change_point_equiv :
    ∃ u : Points4 A (i.comp j) ≃+ Points4 (baseChange8 j A) i,
    ∀ P, (u P).toSchemeHom ≫ pullback.fst A.X.hom (specMap4 j) = P.toSchemeHom := by
  have comp : specMap4 (i.comp j) = specMap4 i ≫ specMap4 j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : specOver4 i ⟶ (Over.pullback (specMap4 j)).obj (specOver4 (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specMap4 i) ((Category.id_comp _).trans comp))
      (pullback.lift_snd ..)
  let u : Points4 A (i.comp j) →+ Points4 (baseChange8 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specMap4 j)).map P.toOverHom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specMap4 j)) P.toOverHom
        Q.toOverHom)).trans
        (MonObj.comp_mul (M := (baseChange8 j A).X) ..)
  have fst (P) : (u P).toSchemeHom ≫ pullback.fst A.X.hom (specMap4 j) = P.toSchemeHom := by
    change (pullback.lift (𝟙 _) (specMap4 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => Points4.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.toSchemeHom ≫ pullback.fst A.X.hom (specMap4 j)) ?_),
      Points4.ext (pullback.hom_ext (fst _) ((Over.w (Points4.toOverHom _)).trans
        (Over.w Q.toOverHom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.toSchemeHom ≫ ·) pullback.condition).trans
    ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specMap4 j) (Over.w Q.toOverHom)).trans comp.symm

end

theorem geometric_n_torsion_encard {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : GeometricPoints2 A | n • P = 0}.encard = (n ^ (2 * dimension6 A) : ℕ) := by
  have e : {P : GeometricPoints2 A | n • P = 0}.ncard = n ^ (2 * dimension6 A) :=
    (geometric_division_and_torsion K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem rational_n_torsion_encard_of_fixed {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : GeometricPoints2 A, n • P = 0 → ∀ s : absoluteFixingGroup2 K, s • P = P) :
    {P : Points4 A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dimension6 A) : ℕ) := by
  let f : Points4 A (RingHom.id K) →+ GeometricPoints2 A :=
    Points4.mapPoints A (algebraMap K AlgebraicClosureRat) rfl
  have inj : Function.Injective f :=
    map_points_injective_of_fields ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K AlgebraicClosureRat) (algebraMap K AlgebraicClosureRat) rfl
  rw [← geometric_n_torsion_encard A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := galois_fixed_point_descent K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem exists_full_rational_torsion : FullRationalTorsionExistence := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := exists_period_lattice_realization g
  obtain ⟨Z, hDataZ⟩ := exists_finite_fixer_of_finite_set (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (geometric_n_torsion_encard A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set AlgebraicClosureRat)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : AlgebraicIntermediateField2 := K ⊔ adjoin ℚ (Z : Set AlgebraicClosureRat)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : GeometricPoints2 A ≃+ GeometricPoints2 (baseChange8 j A), _ :=
    exists_base_change_point_equiv j A (algebraMap L AlgebraicClosureRat)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have target_matches : dimension6 (baseChange8 j A) = dimension6 A := by
    have e := geometric_n_torsion_encard (baseChange8 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero,
        geometric_n_torsion_encard A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, baseChange8 j A, target_matches,
    target_matches ▸ rational_n_torsion_encard_of_fixed _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ P.toSchemeHom = P.toSchemeHom :=
    congrArg Points2.toSchemeHom
    (hDataZ ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine Points4.ext (pullback.hom_ext ?_ ((Over.w (Points4.toOverHom _)).trans
    (Over.w (Points4.toOverHom _)).symm))
  exact ((Category.assoc (specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat)) _ _).trans
    (congrArg (specMap4 (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open CategoryTheory AlgebraicGeometry Limits

private theorem dimension_le_of_krullDim_le {F : Type} [Field F] (A : AbelianVariety5 F) {g : ℕ}
    (hg : topologicalKrullDim A.X.left ≤ g) : dimension6 A ≤ g := by
  unfold dimension6
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dim_base_change_field_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : AbelianVariety5 F) :
    dimension6 (baseChange8 φ.toRingHom A) = dimension6 A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specMap4 φ.toRingHom) : Scheme) =
    topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specMap4 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem torsion_encard_le_of_injective {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem torsion_encard_le_base_change {F K : Type} [Field F] [Field K] (j : F →+* K)
    [Epi (specMap4 j)] (A : AbelianVariety5 F) :
    {P : Points4 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : Points4 (baseChange8 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := exists_base_change_point_equiv j A (RingHom.id K)
  refine le_trans (torsion_encard_le_of_injective
    (Points4.mapPoints A (i := RingHom.id F) (i' :=
      (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => Points4.ext ?_) (torsion_encard_le_of_injective u.toAddMonoidHom u.injective)
  have k : specMap4 j ≫ P.toSchemeHom = specMap4 j ≫ Q.toSchemeHom :=
    congrArg Points4.toSchemeHom e
  exact (cancel_epi _).1 k

private theorem torsion_encard_le_field_equiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K)
    (A : AbelianVariety5 F) :
    {P : Points4 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : Points4 (baseChange8 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder
        P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact torsion_encard_le_base_change φ.toRingHom A

theorem IsUniformTorsionBound.encard_le_bound {g d t : ℕ} (h : IsUniformTorsionBound g d t) (F : Type) [Field F]
    [NumberField F] (A : AbelianVariety5 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : Points4 A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : AlgebraicIntermediateField2, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosureRat).fieldRange,
      ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosureRat)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (torsion_encard_le_field_equiv φ.toRingEquiv A).trans
    (h K _ hK ((dim_base_change_field_equiv φ.toRingEquiv A).trans_le (dimension_le_of_krullDim_le A hg))).1

end Reduction24

end
