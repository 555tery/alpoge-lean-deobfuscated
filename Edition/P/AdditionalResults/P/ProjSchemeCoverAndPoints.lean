/- Reading edition
Develops affine open immersion sections and degree-zero localization charts for Proj of a
degree-one generated graded algebra, proves geometric integrality and properness,
constructs its projective coordinate cover, and characterizes ring-valued points by
homogeneous equations.
-/

import P.AdditionalResults.P.ProjectiveCoversAndDensityDefs
import P.AdditionalResults.G.GeometricIntegralityDescent

namespace Torsion5

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AbelianVarietyArithmetic Hypotheses HomogeneousLocalization
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} (j : Spec (.of S) ⟶ Y)
  [IsOpenImmersion j]

noncomputable def immersionSectionHom : S →+* Γ(Y, j ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ (j.appIso ⊤).inv).hom

theorem immersion_section_hom_surjective : Function.Surjective (immersionSectionHom j) :=
  (ConcreteCategory.bijective_of_isIso _).2

theorem ev_immersion_section_hom (φ : S →+* R) : ⊤ ≤ (specMap2 φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) ∧
    ∀ a, ev (specMap2 φ ≫ j) (j ''ᵁ ⊤) (immersionSectionHom j a) = φ a := by
  have h : ⊤ ≤ j ⁻¹ᵁ (j ''ᵁ ⊤) := (j.preimage_image_eq ⊤).ge
  have h' : ⊤ ≤ (specMap2 φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) := fun x _ => h (Set.mem_univ (specMap2 φ x))
  refine ⟨h', fun a => ?_⟩
  rw [ev, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (specMap2 φ) j _ ⊤ ⊤ h le_rfl]
  refine (congrArg (fun f => f.hom (j.appLE _ ⊤ h (immersionSectionHom j a)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))).trans ?_
  rw [← Scheme.Hom.appIso_hom']
  simp [immersionSectionHom]

theorem factor_through_open_immersion {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ (j ''ᵁ ⊤)) :
    ∃ φ : S →+* R, P = specMap2 φ ≫ j := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j P (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, -, e⟩ := h (Set.mem_univ x)
    exact ⟨y, e⟩))
  exact ⟨φ.hom, (IsOpenImmersion.lift_fac j P _).symm.trans (congrArg (· ≫ j) hφ.symm)⟩

theorem basic_open_immersion_section (a : S) : Y.basicOpen (immersionSectionHom j a) = j ''ᵁ PrimeSpectrum.basicOpen a := by
  rw [← basicOpen_eq_of_affine (R := .of S), Scheme.image_basicOpen]
  rfl

theorem eval2_smul_of_homogeneous {ι : Type} {Q : MvPolynomial ι S} {l : ℕ} (h : Q.IsHomogeneous l) (e : S →+* R)
    (c : R) (v : ι → R) : eval₂ e (c • v) Q = c ^ l * eval₂ e v Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hd]
  ring

end

theorem geom_integral_of_open_immersion {F : Type} [Field F] {V Y : Scheme.{0}} (v : V ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsOpenImmersion v] [Nonempty V] [GeometricallyIntegral s] : GeometricallyIntegral (v ≫ s) := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : IsIntegral (pullback s y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K y
  have : Surjective y := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective a := MorphismProperty.of_isPullback h.flip ‹_›
  have : Nonempty Z := a.surjective.nonempty
  exact isIntegral_of_isOpenImmersion (h.isoPullback.hom ≫
    (pullbackRightPullbackFstIso s y v).inv ≫ pullback.snd v (pullback.fst s y))

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]

theorem pow_mul_away_mk {f : A} (hf : f ∈ 𝒜 1) (n : ℕ) (a : A) (ha) :
    algebraMap A (Localization.Away f) f ^ n *
      algebraMap _ (Localization.Away f) (Away.mk 𝒜 hf n a ha) = algebraMap A _ a := by
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk', ← map_pow]
  exact IsLocalization.mk'_spec' _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

noncomputable def baseToAway (f : A) : K →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap K (𝒜 0))

theorem localization_comp_base_to_away (f : A) : (algebraMap _ (Localization.Away f)).comp (baseToAway 𝒜 f) =
    (algebraMap A _).comp (algebraMap K A) :=
  RingHom.ext fun _ => Localization.mk_one_eq_algebraMap _

noncomputable def projOver : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ specMap2 (algebraMap K (𝒜 0)))

section
variable {𝒜} {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)

noncomputable def projAwayChart : Spec (.of (Away 𝒜 f)) ⟶ (projOver 𝒜).left := Proj.awayι 𝒜 f hf hm

instance : IsOpenImmersion (projAwayChart hf hm) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 f hf hm))

theorem proj_away_chart_image_top : projAwayChart hf hm ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (Proj.opensRange_awayι 𝒜 f hf hm)

theorem proj_away_chart_comp_hom : projAwayChart hf hm ≫ (projOver 𝒜).hom = specMap2 (baseToAway 𝒜 f) :=
  (Proj.awayι_toSpecZero_assoc 𝒜 f hf hm _).trans (Spec.map_comp _ _).symm

theorem spec_away_map_comp_chart {R : Type} [CommRing R] {g x : A} {n : ℕ} (hg : g ∈ 𝒜 n) (hx : x = f * g)
    (h : x ∈ 𝒜 (m + n)) (h' : 0 < m + n) (φ : Away 𝒜 x →+* R) :
    specMap2 (φ.comp (awayMap 𝒜 hg hx)) ≫ projAwayChart hf hm = specMap2 φ ≫ projAwayChart h h' := by
  rw [specMap2, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg _ (Proj.SpecMap_awayMap_awayι 𝒜 hf hm hg hx)

theorem exists_away_hom_of_mem_chart {R : Type} [CommRing R] {e : K →+* R} {P : spec e ⟶ projOver 𝒜}
    (h : ⊤ ≤ P.left ⁻¹ᵁ (projAwayChart hf hm ''ᵁ ⊤)) : ∃ φ : Away 𝒜 f →+* R, φ.comp (baseToAway 𝒜 f) = e ∧
      ∀ a, ev P.left (projAwayChart hf hm ''ᵁ ⊤) (immersionSectionHom _ a) = φ a := by
  obtain ⟨φ, hφ⟩ := factor_through_open_immersion _ h
  refine ⟨φ, congrArg CommRingCat.Hom.hom (Spec.map_injective (Eq.trans ?_ (Over.w P))),
    fun a => hφ ▸ (ev_immersion_section_hom _ φ).2 a⟩
  refine Eq.trans ?_ (congrArg (· ≫ (projOver 𝒜).hom) hφ.symm)
  rw [Category.assoc, proj_away_chart_comp_hom, ← Spec.map_comp]
  rfl

end

theorem proj_geometrically_integral [IsDomain A] [GeometricallyIntegral (specMap2 (algebraMap K A))] {f : A}
    (hf : f ∈ 𝒜 1) (hfNe : f ≠ 0) : GeometricallyIntegral (projOver 𝒜).hom := by
  have inj : ∀ g : A, Function.Injective (algebraMap (Away 𝒜 g) (Localization.Away g)) :=
    fun g => val_injective _
  have : AlgebraicGeometry.IsReduced (projOver 𝒜).left := by
    have : ∀ i, IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := fun i =>
      have := isReduced_of_injective _ (inj i.2.1)
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Away 𝒜 i.2.1))))
    exact IsReduced.of_openCover _ (Proj.affineOpenCover 𝒜).openCover
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hfNe)
  have : IsDominant (specMap2 (algebraMap (Away 𝒜 f) (Localization.Away f))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (inj f)).trans_le bot_le)⟩
  have : IsDominant (projAwayChart hf one_pos) := by
    let η : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h => hfNe (h (show f ∈
      HomogeneousIdeal.irrelevant 𝒜 from DirectSum.decompose_of_mem_ne 𝒜 hf one_ne_zero))⟩
    refine ⟨fun x => closure_mono (s := {η}) (Set.singleton_subset_iff.2 ?_)
      ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).1 (bot_le (a := x.asHomogeneousIdeal)))⟩
    exact (Proj.opensRange_awayι 𝒜 f hf one_pos).ge (show η ∈ Proj.basicOpen 𝒜 f from hfNe)
  let u := specMap2 (algebraMap (Away 𝒜 f) (Localization.Away f)) ≫ projAwayChart hf one_pos
  have : QuasiSeparatedSpace (projOver 𝒜).left := inferInstanceAs (QuasiSeparatedSpace (Proj 𝒜))
  have := IsSchemeTheoreticallyDominant.of_isDominant u
  have : GeometricallyIntegral (u ≫ (projOver 𝒜).hom) := by
    rw [Category.assoc, proj_away_chart_comp_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, localization_comp_base_to_away,
      CommRingCat.ofHom_comp, Spec.map_comp]
    exact geom_integral_of_open_immersion _ _
  exact GeometricIntegralityDescent.geometricallyIntegral_of_dominant u _

variable {𝒜} {π : MvPolynomial ι K →ₐ[K] A}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
theorem map_var_mem_deg_one (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X K i, rfl⟩

theorem eval2_ratios_eq_away_mk (j : ι) {p : MvPolynomial ι K} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    eval₂ (baseToAway 𝒜 _) (fun i => Away.isLocalizationElem (map_var_mem_deg_one h j) (map_var_mem_deg_one h i)) p =
      Away.mk 𝒜 (map_var_mem_deg_one h j) n (π p) ha := by
  refine val_injective _ ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X j)))
    (π (X j))).pow n |>.mul_left_cancel ?_)
  refine Eq.trans ?_ (pow_mul_away_mk 𝒜 (map_var_mem_deg_one h j) n _ ha).symm
  rw [← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, ← eval2_smul_of_homogeneous hp, localization_comp_base_to_away,
    show π p = eval₂ (algebraMap K A) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
    eval₂_comp_left]
  congr 1
  funext i
  exact (pow_mul_away_mk 𝒜 (map_var_mem_deg_one h j) 1 (π (X i) ^ 1) _).trans (congrArg _ (pow_one _)) |>
    (congrArg (· * _) (pow_one _).symm).trans

theorem proj_is_proper [Finite ι] (hπ : Function.Surjective π) : IsProper (projOver 𝒜).hom := by
  have : Algebra.FiniteType K A := .of_surjective π hπ
  have : IsScalarTower K (𝒜 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := .of_restrictScalars_finiteType K _ _
  have : IsClosedImmersion (specMap2 (algebraMap K (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫ _))

noncomputable def projCoordCover (hπ : Function.Surjective π) : ProjectiveCoordCover (projOver 𝒜) ι where
  U j := projAwayChart (map_var_mem_deg_one h j) one_pos ''ᵁ ⊤
  t j i := immersionSectionHom _ (Away.isLocalizationElem (map_var_mem_deg_one h j) (map_var_mem_deg_one h i))
  isAffineOpen_chart j := (isAffineOpen_top _).image_of_isOpenImmersion _
  cover := by
    simp only [proj_away_chart_image_top]
    refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, map_var_mem_deg_one h i⟩) (eq_top_iff.2 fun a _ => ?_)
    obtain ⟨p, rfl⟩ := hπ a
    induction p using MvPolynomial.induction_on with
    | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap K (𝒜 0) a)
    | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  one j := by
    rw [← map_one (immersionSectionHom _)]
    exact congrArg _ (val_injective _ ((Localization.mk_self
      (⟨_, 1, rfl⟩ : Submonoid.powers (π (X j)))).trans val_one.symm))
  inf i j := by
    refine Eq.trans ?_ (basic_open_immersion_section _ _).symm
    rw [← Proj.awayι_preimage_basicOpen 𝒜 _ one_pos _ one_pos, proj_away_chart_image_top (map_var_mem_deg_one h i),
      Scheme.Hom.image_top_eq_opensRange]
    exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).symm
  mul R _ P i j k hi hj := by
    have m := SetLike.mul_mem_graded (map_var_mem_deg_one h j) (map_var_mem_deg_one h i)
    obtain ⟨φ, rfl⟩ := factor_through_open_immersion (projAwayChart m two_pos) (P := P) (by
      rw [proj_away_chart_image_top] at hi hj ⊢
      rw [Proj.basicOpen_mul]
      exact fun x hx => ⟨hj hx, hi hx⟩)
    have k₁ := (ev_immersion_section_hom (projAwayChart (map_var_mem_deg_one h j) one_pos) (φ.comp (awayMap 𝒜 (map_var_mem_deg_one h i) rfl))).2
    have k₂ := (ev_immersion_section_hom (projAwayChart (map_var_mem_deg_one h i) one_pos)
      (φ.comp (awayMap 𝒜 (map_var_mem_deg_one h j) (mul_comm _ _)))).2
    rw [spec_away_map_comp_chart _ _ _ _ m two_pos] at k₁ k₂
    refine (k₁ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k₁ _) (k₂ _)).symm)
    simp only [RingHom.comp_apply, ← map_mul φ, awayMap_mk]
    refine congrArg _ (val_injective _ ?_)
    simp only [val_mul, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  gen j s := by
    obtain ⟨z, rfl⟩ := immersion_section_hom_surjective _ s
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (map_var_mem_deg_one h j) z
    obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
    refine ⟨p, fun R _ e P hP => ?_⟩
    obtain ⟨φ, rfl, k⟩ := exists_away_hom_of_mem_chart _ _ hP
    refine (k _).trans ?_
    rw [← eval2_ratios_eq_away_mk h j hp, eval₂_comp_left]
    exact congrArg (eval₂ _ · p) (funext fun i => (k _).symm)

theorem exists_proj_point_iff_vanish (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) {R : Type} [CommRing R] (e : K →+* R)
    {y : ι → R} (hy : ∃ j, IsUnit (y j)) : (∃ P : spec e ⟶ projOver 𝒜, (projCoordCover h hπ).FieldInequalityAt P.left y) ↔
      ∀ (p : MvPolynomial ι K) d, p.IsHomogeneous d → π p = 0 → eval₂ e y p = 0 := by
  constructor
  · rintro ⟨P, j, hP, -, e1⟩ p d hp h0
    obtain ⟨φ, rfl, k⟩ := exists_away_hom_of_mem_chart _ _ hP
    rw [show y = y j • φ ∘ fun i => Away.isLocalizationElem (map_var_mem_deg_one h j) (map_var_mem_deg_one h i) from
      funext fun i => (e1 i).trans (congrArg _ (k _)), eval2_smul_of_homogeneous hp, ← eval₂_comp_left,
      eval2_ratios_eq_away_mk h j hp (h0 ▸ zero_mem _), show Away.mk _ _ _ _ _ = 0 from val_injective _ (by
        simp [h0, Localization.mk_zero]), map_zero, mul_zero]
  · intro H
    obtain ⟨j, hj⟩ := hy
    let ψ : A →+* R := π.toRingHom.liftOfSurjective hπ ⟨eval₂Hom e y, fun p hp => by
      rw [RingHom.mem_ker, ← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun n _ => H _ n (homogeneousComponent_isHomogeneous n p) (hk p n hp)⟩
    have hψ : ∀ p, ψ (π p) = eval₂ e y p := RingHom.liftOfSurjective_comp_apply _ _ _
    have u : IsUnit (ψ (π (X j))) := by rwa [hψ, eval₂_X]
    let l := IsLocalization.Away.lift (S := Localization.Away (π (X j))) _ u
    let φ := l.comp (algebraMap (Away 𝒜 (π (X j))) _)
    have k := ev_immersion_section_hom (projAwayChart (map_var_mem_deg_one h j) one_pos) φ
    refine ⟨Over.homMk (specMap2 φ ≫ projAwayChart (map_var_mem_deg_one h j) one_pos) ?_, j, k.1, hj,
      fun i => Eq.trans ?_ (congrArg _ (k.2 _).symm)⟩
    · refine (Category.assoc _ _ _).trans ?_
      rw [proj_away_chart_comp_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, localization_comp_base_to_away,
        ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
      exact congrArg specMap2 (RingHom.ext fun a =>
        (congrArg ψ (π.commutes a).symm).trans ((hψ _).trans (eval₂_C _ _ _)))
    · have := congrArg l (pow_mul_away_mk 𝒜 (map_var_mem_deg_one h j) 1 (π (X i) ^ 1) (by simpa using map_var_mem_deg_one h i))
      simp only [map_mul, pow_one, l, IsLocalization.Away.lift_eq, hψ, eval₂_X] at this
      simpa [φ, l, Away.isLocalizationElem] using this.symm

end Torsion5
