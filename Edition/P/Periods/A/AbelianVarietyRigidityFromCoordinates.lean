/- Reading edition
Constructs morphisms from containment of geometric coordinate sets and proves that
identical coordinate sets with a common origin yield isomorphic abelian varieties.
-/

import P.ExplicitBounds.P.ProjectivePointLawsAndMorphismGluing
import P.Periods.G.GoodReductionIsomorphismBound

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open AlgebraicGeometry CategoryTheory NumberField

structure importedCharts {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self2 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → evalSection P (domain j) (ratio j k) = evalSection P (domain j)
      (ratio j i) * evalSection P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : specOver4 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      evalSection P.left (domain j) s = p.eval₂ e fun i => evalSection P.left (domain j) (ratio j i)

def importedCharts.HasChartCoordinates {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : importedCharts X ι)
    {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * evalSection P (c.domain j) (c.ratio j i)

def HasBoundedEquations (H : ℕ) {K : AlgebraicIntermediateField2} (p : K → Prop) (A : AbelianVariety5 K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : importedCharts A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.HasChartCoordinates (0 : GeometricPoints2 A).toSchemeHom (fun i => o i) ∧ (∀ i, p (o i)) ∧
      (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → AlgebraicClosureRat, (∃ P : GeometricPoints2 A, c.HasChartCoordinates P.toSchemeHom y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : AlgebraicClosureRat) * ∏ j, y (μ j) = 0

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization
namespace Reduction24

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem sections_agree_of_affine_image {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of AlgebraicClosureRat))
    [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W)
      {s s' : Spec (.of AlgebraicClosureRat) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have hBijective := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _
      (Scheme.ΓSpecIso (.of AlgebraicClosureRat)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp hBijective)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : AlgebraicIntermediateField2} {A B : AbelianVariety5 K}

theorem eq_one_of_left_and_diagonal_eq_one {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1)
    (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens :=
    ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base
    ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (hom_ext_on_open_of_points (geometric_points_meet_locally_closed (algebraMap K AlgebraicClosureRat)
      (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (specOver4 (algebraMap K AlgebraicClosureRat) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of AlgebraicClosureRat)) (specMap4 (algebraMap K AlgebraicClosureRat))
      A.X.hom))
  have : UniversallyClosed (fst (specOver4 (algebraMap K AlgebraicClosureRat)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := sections_agree_of_affine_image (fst (specOver4 (algebraMap K AlgebraicClosureRat)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of AlgebraicClosureRat) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (specOver4 (algebraMap K AlgebraicClosureRat)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left
      (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
    Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by
      simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

theorem exists_morphism_of_chart_points2 (c : importedCharts A.X I) (c' : importedCharts B.X I)
    (h : ∀ (y : I → AlgebraicClosureRat) (P : GeometricPoints2 A), c.HasChartCoordinates P.toSchemeHom y →
      ∃ Q : GeometricPoints2 B, c'.HasChartCoordinates Q.toSchemeHom y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → AlgebraicClosureRat) (P : GeometricPoints2 A) (Q : GeometricPoints2 B),
      c.HasChartCoordinates P.toSchemeHom y → c'.HasChartCoordinates Q.toSchemeHom y →
      P.toOverHom ≫ f = Q.toOverHom := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : ProjectiveCoordinateCover A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : ProjectiveCoordinateCover B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : GeometricPoints2 A => d.exists_projective_coords_of_local_ring P.toSchemeHom
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : GeometricPoints2 A} {y} (k : d.HasProjectiveCoords P.toSchemeHom y) :
    d'.HasProjectiveCoords (φ P).toSchemeHom y :=
    (ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul d' (hφ P)).2 ((ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul d
      (hx P)).1 k)
  obtain ⟨f, hf⟩ :=
    exists_morphism_of_local_coordinates (S := Set.univ) d' (Set.image_univ ▸ geometric_points_meet_locally_closed
    (algebraMap K AlgebraicClosureRat) A.X)
    (fun P => (φ P.1).toOverHom) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m =>
      key (P := Q.1) (by
      have one : evalSection Q.1.left _ (c.ratio j j) = (1 : AlgebraicClosureRat) := by
        rw [c.ratio_self2]
        exact (section_value_eq_morphism m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.toOverHom, trivial⟩).trans (ProjectiveCoordinateCover.HasProjectiveCoords.ext d'
    (key k) k')⟩

theorem isomorphic_of_same_coordinates (c : importedCharts A.X I) (c' : importedCharts B.X I)
    (h : ∀ y : I → AlgebraicClosureRat, (∃ P : GeometricPoints2 A, c.HasChartCoordinates P.toSchemeHom y) ↔
      ∃ Q : GeometricPoints2 B, c'.HasChartCoordinates Q.toSchemeHom y) {o : I → AlgebraicClosureRat}
    (zero : c.HasChartCoordinates (0 : GeometricPoints2 A).toSchemeHom o) (zero' : c'.HasChartCoordinates
      (0 : GeometricPoints2 B).toSchemeHom o) : AreIsomorphic A B := by
  obtain ⟨f, hf⟩ := exists_morphism_of_chart_points2 c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := exists_morphism_of_chart_points2 c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom]
    {C : AbelianVariety5 K} {u v : T ⟶ C.X}
      (k : ∀ P : specOver4 (algebraMap K AlgebraicClosureRat) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    over_hom_ext_of_points (S := Set.univ) (Set.image_univ ▸ geometric_points_meet_locally_closed
      (algebraMap K AlgebraicClosureRat) T) fun P _ => k P
  have point {C : AbelianVariety5 K} (d : importedCharts C.X I) (P : GeometricPoints2 C) :
    ∃ y, d.HasChartCoordinates P.toSchemeHom y :=
    ProjectiveCoordinateCover.exists_projective_coords_of_local_ring ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.toSchemeHom
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by
    rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := eq_one_of_left_and_diagonal_eq_one (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩,
    .mk' (fun P => Additive.ofMul (P.toOverHom ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans
      (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans
      (hf y P Q k' k))
  change (P.toOverHom * Q.toOverHom) ≫ f = P.toOverHom ≫ f * Q.toOverHom ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end Reduction24

end
