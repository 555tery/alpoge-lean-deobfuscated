/- Reading edition
Defines compatible period and torsion models, descends equivariant complex homomorphisms
to algebraic homomorphisms on geometric points, and proves that torsion determines such
maps.
-/

import Mathlib.AlgebraicGeometry.SpreadingOut
import P.ExplicitBounds.L.LinearLiftsAndProjectiveCoordinateRatios
import P.ExplicitBounds.S.SymplecticLatticesAndThetaActions

section

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure} {g : ℕ}

abbrev ComplexPoints2 (A : AbelianVariety4 K) (e : RationalAlgebraicClosure →+* ℂ) :=
  Points2 A (e.comp (algebraMap K RationalAlgebraicClosure))

abbrev complexPointAutAction (A : AbelianVariety4 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    ComplexPoints2 A e →+ ComplexPoints2 A e :=
  Points2.mapPoints A (σ : ℂ →+* ℂ) (complex_aut_comp_fixes_subfield_embedding h)

structure IsPeriodUniformization (A : AbelianVariety4 K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e) : Prop where
  dim : dimension2 A = g
  sg : IsPeriodMatrix Ω
  ker : j.ker ≤ standardLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    IsNormalizedComplexUniformization t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ periodMap Ω a)

structure IsCompatibleTorsionModel (A : AbelianVariety4 K) (X : AlgebraicThetaModel M e ε (Fin g))
    (π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ integerLattice2 _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ integerLattice2 _, π (m • l) = 0
  hSurj28 : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  is_galois_of_algebraic_alg_closed : ∀ (γ : absoluteFixingGroup M) (σ : absoluteFixingGroup K), σ.1 = γ.1 → ∀ a a' : RationalCoordinatePair (Fin g),
    σ • π a = π a' → X.Φ γ a = a'
  hAnalytic2 : ∃ j, IsPeriodUniformization A X.Ω j ∧ ∀ a, Points2.mapPoints A e rfl (π a) = j (rationalToRealPair a)

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev toVariety4 (A : AbelianVariety5 K) : AbelianVariety4 K := ⟨A.X, A.grp, A.proper, A.integral⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}

theorem exists_nsmul_image_eq_zero (h : IsCompatibleTorsionModel A X π) (a) :
    ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := exists_nsmul_mem_lattice a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

end

section

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}
section
open Limits MonObj

private theorem complex_point_affine_factorization {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z)
    {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMap3 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by
    rw [specMap3, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

private theorem spec_map_injective2 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : specMap3 a = specMap3 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem epi_spec_map_field_embedding {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMap3 i) := by
  have : Flat (specMap3 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMap3 i) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

private theorem descend_fixed_complex_point {Z : Scheme.{0}} {L : Type} [Field L]
    (i : L →+* ℂ)
    (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMap3 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMap3 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := complex_point_affine_factorization y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using pow_mem_subfield_of_fixed_by_auts 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, specMap_comp4] at this
      exact RingHom.congr_fun (spec_map_injective2 this) r
  refine ⟨specMap3 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ,
    ?_⟩
  rw [← Category.assoc, specMap_comp4]
  exact congrArg (specMap3 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

private theorem exists_generic_complex_point_orbit {W : Scheme.{0}} [IsIntegral W]
    (t : W ⟶ Spec (.of RationalAlgebraicClosure))
    [LocallyOfFiniteType t]
    (e : RationalAlgebraicClosure →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMap3 i ≫ W.fromSpecStalk _) ≫ t = specMap3 e ∧
        IsDominant (specMap3 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMap3 (σ : ℂ →+* ℂ) ≫ specMap3 i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_rational_algebraic_closure
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of RationalAlgebraicClosure), ⊤) :=
      (Scheme.ΓSpecIso (.of RationalAlgebraicClosure)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of RationalAlgebraicClosure), ⊤)) :=
      Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_algClosed_bridge_containing_set e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have one_le_I_two : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((one_le_I_two _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact specMap_comp4 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := exists_complex_aut_of_countable_field (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, specMap_comp4, ← hb]
    exact congrArg (specMap3 · ≫ _) (RingHom.ext (g := b.hom) hσ)

private theorem glue_of_dominant_agreement {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W]
    (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (hOneLeZ2 : ∀ i, ζ i ≫ C.f i = ξ) (hMulVec8 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have hGlueIota := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (hOneLeZ2 P).trans (hOneLeZ2 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, hOneLeZ2]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hMulVec8, hMulVec8]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% hGlueIota P, w], hGlueIota⟩

def constantGeometricPoint {T : Scheme.{0}} (t : T ⟶ Spec (.of RationalAlgebraicClosure)) (P : AlgebraicPoints2 A) :
    Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ specOver3 (algebraMap K RationalAlgebraicClosure)) ≫ P.toOverHom

private theorem eval_mul_constant_point {T : Scheme.{0}} {t : T ⟶ Spec (.of RationalAlgebraicClosure)} {R : Type}
    [CommRing R] {c : RationalAlgebraicClosure →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap3 c) {a}
      (ha : c.comp (algebraMap K RationalAlgebraicClosure) = a)
    (x : Over.mk (t ≫ specMap3 (algebraMap K RationalAlgebraicClosure)) ⟶ A.X) {Q : Points2 A a}
      (h : s ≫ x.left = Q.toSchemeHom)
    (P : AlgebraicPoints2 A) :
      s ≫ (x * constantGeometricPoint t P).left = (Q + Points2.mapPoints A c ha P).toSchemeHom := by
  have := MonObj.comp_mul (overPointOfBaseChange t ha s hs) x (constantGeometricPoint t P)
  rw [show overPointOfBaseChange t ha s hs ≫ x = Q.toOverHom from Over.OverMorphism.ext h,
    show overPointOfBaseChange t ha s hs ≫ constantGeometricPoint t P = (Points2.mapPoints A c ha P).toOverHom
      from Over.OverMorphism.ext
      ((Category.assoc s t P.toSchemeHom).symm.trans (congrArg (· ≫ P.toSchemeHom) hs))] at this
  exact congrArg CommaMorphism.left this

private theorem geometric_point_map_id (P : AlgebraicPoints2 A) :
    Points2.mapPoints A (RingHom.id RationalAlgebraicClosure) (id_comp_algebraMap K) P = P :=
  Points2.ext ((congrArg (· ≫ P.toSchemeHom) (specMap_id RationalAlgebraicClosure)).trans
    (Category.id_comp _))

def translationByPoint (P : AlgebraicPoints2 A) : geometricBaseChange A ⟶ geometricBaseChange A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * constantGeometricPoint
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translation_comp_snd (P : AlgebraicPoints2 A) :
    translationByPoint P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem local_point_comp_translation {R : Type} [CommRing R] {c : RationalAlgebraicClosure →+* R} {a}
    (ha : c.comp (algebraMap K RationalAlgebraicClosure) = a) (Q : Points2 A a) (P : AlgebraicPoints2 A) :
    baseChangePoint c ha Q ≫ translationByPoint P = baseChangePoint c ha (Q + Points2.mapPoints A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, translationByPoint, pullback.lift_fst, quotient_local_point_fst]
      exact eval_mul_constant_point (quotient_local_point_snd _ _ _) ha _ (quotient_local_point_fst _ _ _) P)
  (by rw [Category.assoc, translation_comp_snd, quotient_local_point_snd, quotient_local_point_snd])

private theorem translation_comp_eq_id_of_add_eq_zero {P Q : AlgebraicPoints2 A} (h : P + Q = 0) :
    translationByPoint P ≫ translationByPoint Q = 𝟙 _ := pullback.hom_ext
  (base_change_hom_ext (by
    simp only [Category.assoc, pullback.condition, translation_comp_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, local_point_comp_translation_assoc, local_point_comp_translation_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translation_comp_snd, translation_comp_snd, Category.id_comp])

instance (P : AlgebraicPoints2 A) : IsIso (translationByPoint P) :=
  ⟨translationByPoint (-P), translation_comp_eq_id_of_add_eq_zero (add_neg_cancel P),
    translation_comp_eq_id_of_add_eq_zero (neg_add_cancel P)⟩

private theorem exists_local_point_of_base_map {R : Type} [CommRing R] {c : RationalAlgebraicClosure →+* R} {a}
    (ha : c.comp (algebraMap K RationalAlgebraicClosure) = a)
    {s : Spec (.of R) ⟶ geometricBaseChange A} (hs : s ≫ pullback.snd _ _ = specMap3 c) :
      ∃ Q, s = baseChangePoint c ha Q :=
  ⟨pointOfSchemeHom (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, specMap_comp4, ha]),
    pullback.hom_ext (by rw [quotient_local_point_fst]; rfl) (by rw [quotient_local_point_snd, hs])⟩

theorem exists_algebraic_hom_of_equivariance (f : ComplexPoints2 A e →+ ComplexPoints2 B e)
    (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (complexPointAutAction A (fun z _ => k z) Q) = complexPointAutAction B (fun z _ => k z) (f Q)) :
    ∃ φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B, IsAlgebraicHom φ ∧ ∀ P,
      Points2.mapPoints B e rfl (φ P) = f (Points2.mapPoints A e rfl P) := by
  have := epi_spec_map_field_embedding e
  choose φ hφ using fun P : AlgebraicPoints2 A => show ∃ R,
    Points2.mapPoints B e rfl R = f (Points2.mapPoints A e rfl P) by
    obtain ⟨y, hy⟩ :=
      descend_fixed_complex_point e (f (Points2.mapPoints A e rfl P)).toSchemeHom fun σ
      k => congrArg Points2.toSchemeHom
      ((h σ k _).symm.trans (congrArg f (map_point_comp (RingHom.ext k) _ _ rfl P)))
    exact ⟨pointOfSchemeHom y (by
      rw [← cancel_epi (specMap3 e), reassoc_of% hy, point_comp_structure_map2,
        specMap_comp4]),
      Points2.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => map_points_injective_of_fields B e rfl (by
    simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant⟩ := exists_generic_complex_point_orbit (pullback.snd _ _ : geometricBaseChange A ⟶ _) e
  obtain ⟨Q, hQ⟩ := exists_local_point_of_base_map rfl one_le_I_two
  have mv : ∀ (σ : RingAut ℂ) R,
    specMap3 (σ : ℂ →+* ℂ) ≫ baseChangePoint e rfl Q = baseChangePoint e rfl R →
      specMap3 (σ : ℂ →+* ℂ) ≫ (f Q).toSchemeHom = (f R).toSchemeHom := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, quotient_local_point_snd, quotient_local_point_fst, specMap_comp4] at k k'
    exact congrArg Points2.toSchemeHom
      ((h σ (RingHom.congr_fun (spec_map_injective2 k)) Q).symm.trans
      (congrArg f (Points2.ext k')))
  obtain ⟨y, hy⟩ := descend_fixed_complex_point i (f Q).toSchemeHom fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, specMap_comp4, RingHom.ext (f := RingHom.comp _ i) k])
  have := epi_spec_map_field_embedding i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : geometricBaseChange A ⟶ _) ≫ specMap3 (algebraMap F RationalAlgebraicClosure)) B.X.hom
      (x := genericPoint _) y
    ((cancel_epi (specMap3 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, point_comp_structure_map2, ← specMap_comp4, ← one_le_I_two, Category.assoc,
        Category.assoc])))
  obtain ⟨ξ, n1, hFirstBound4⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = baseChangePoint e rfl Q ∧
    ξ ≫ ρ = (f Q).toSchemeHom :=
    ⟨specMap3 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at alpha_add_three_le_two_pow_I_two one_le_second_constant
  let t := U.ι ≫ (pullback.snd _ _ : geometricBaseChange A ⟶ _)
  let r : Over.mk (t ≫ specMap3 (algebraMap F RationalAlgebraicClosure)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (geometricBaseChange A) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : geometricBaseChange A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMap3 (RingHom.id RationalAlgebraicClosure) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specMap_id RationalAlgebraicClosure).symm⟩
  obtain ⟨P₀, h₀⟩ :=
    exists_local_point_of_base_map (id_comp_algebraMap K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ translationByPoint (P - P₀) = baseChangePoint _ (id_comp_algebraMap K) P :=
    fun P => by
    rw [reassoc_of% h₀, local_point_comp_translation, geometric_point_map_id, add_sub_cancel]
  let R₀ : AlgebraicPoints2 B := pointOfOverHom (overPointOfBaseChange t (id_comp_algebraMap F) s hs ≫ r)
  let C : (geometricBaseChange A).OpenCover := Scheme.Cover.mkOfCovers (AlgebraicPoints2 A) (fun _ => U)
    (fun P => U.ι ≫ translationByPoint (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, hOneLeZ2, hMulVec8⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ translationByPoint (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := exists_local_point_of_base_map (id_comp_algebraMap K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : geometricBaseChange A ⟶ _) z hMulVec8).trans
          (specMap_id RationalAlgebraicClosure).symm)
      refine hOneLeZ2 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint RationalAlgebraicClosure), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ hOneLeZ2 hMulVec8 using fun P : AlgebraicPoints2 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ translationByPoint (P - P₀) = baseChangePoint e rfl Q ∧ ζ ≫ (r * constantGeometricPoint t (φ P - R₀)).left =
        (f Q + f (Points2.mapPoints A e rfl P₀) - Points2.mapPoints B e rfl R₀).toSchemeHom by
    obtain ⟨σ, hσ⟩ := one_le_second_constant (baseChangePoint e rfl Q ≫ translationByPoint (P₀ - P)) inferInstance
    refine ⟨specMap3 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translation_comp_eq_id_of_add_eq_zero (by
        abel), Category.comp_id], ?_⟩
    rw [local_point_comp_translation] at hσ
    refine (eval_mul_constant_point (c := e) (by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, quotient_local_point_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ hFirstBound4).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ :=
    glue_of_dominant_agreement C (fun P => (r * constantGeometricPoint t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMap3 (algebraMap F RationalAlgebraicClosure)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ translationByPoint _) ≫ _
      rw [Category.assoc, Category.assoc, translation_comp_snd_assoc])) ζ hOneLeZ2 hMulVec8
  refine ⟨G, g1, fun P q hFirstProduct hSecondProduct => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ translationByPoint (P - P₀) := (pullback.hom_ext (by rw [hFirstProduct, quotient_local_point_fst])
    (by rw [hSecondProduct, quotient_local_point_snd, specMap_id])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (eval_mul_constant_point hs (id_comp_algebraMap F) r
    (Q := R₀) rfl _).symm
  rw [geometric_point_map_id, add_sub_cancel]
  rfl

end

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K F M M' : AlgebraicIntermediateField} {A : AbelianVariety4 K} {B : AbelianVariety4 F} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealCoordinatePair (Fin g) →+ ComplexPoints2 A e}
  {j' : RealCoordinatePair (Fin g') →+ ComplexPoints2 B e} {X : AlgebraicThetaModel M e ε (Fin g)}
    {Y : AlgebraicThetaModel M' e ε (Fin g')}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {π' : RationalCoordinatePair (Fin g') →+ AlgebraicPoints2 B}

theorem algebraic_hom_eq_zero_of_torsion {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B}
    (k : IsAlgebraicHom φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  let e : RationalAlgebraicClosure →+* ℂ := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := uniformization_chart_exists K A
  obtain ⟨b⟩ := uniformization_chart_exists F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K RationalAlgebraicClosure))
  obtain ⟨v, hWitness⟩ := b.exp (e.comp (algebraMap F RationalAlgebraicClosure))
  obtain ⟨J, hIndexJ⟩ := exists_algebraic_matrix_lift k a b
  replace hIndexJ := hIndexJ e _ _ rfl rfl u v hu hWitness
  have d := (uniformization_kernel_is_lattice _ _ _ _ _ _ hWitness).1
  have l := linear_map_eq_zero_of_kills_torsion (uniformization_kernel_is_lattice _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ :=
        complex_torsion_lifts_to_geometric
        (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl m₀.ne' q
      rw [mulVecLin_apply, ← hIndexJ, ← hP, extended_hom_on_geometric_points, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, map_points_injective_of_fields A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => map_points_injective_of_fields B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (Points2.mapPoints A e rfl P)
  rw [← extended_hom_on_geometric_points k rfl rfl, ← hx, hIndexJ, ← mulVecLin_apply, l]
  simp

end ArithBounds.AbelianVariety2.Abelian2

end

end

end
