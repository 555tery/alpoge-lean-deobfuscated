/- Reading edition
Expresses section values locally as quotients, computes their differentials in local
coordinates and constructs standard étale charts with dimension equal to the variety
dimension.
-/

import Mathlib.RingTheory.Etale.Weakly
import P.ExplicitBounds.A.AnalyticExponentialsAndEtaleDerivations

namespace ArithBounds.AbelianVariety2

open Filter Topology CategoryTheory AlgebraicGeometry ArithBounds.AbelianVariety2.Complex MonObj
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {V : Y.Opens}

theorem section_value_comp_specMap {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ V) (w : R →+* S) :
    ⊤ ≤ (Affine.specMap5 w ≫ P) ⁻¹ᵁ V ∧ ∀ s, evalSection2 (Affine.specMap5 w ≫ P) V s = w
      (evalSection2 P V s) := by
  have h' : ⊤ ≤ (Affine.specMap5 w ≫ P) ⁻¹ᵁ V := fun x _ => h (Set.mem_univ (Affine.specMap5 w x))
  refine ⟨h', fun s => ?_⟩
  rw [evalSection2, evalSection2, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (Affine.specMap5 w) P V ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE V ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem exists_open_of_affine_open_immersion2 (j₀ : Spec (.of S) ⟶ Y) [IsOpenImmersion j₀] :
    ∃ U : Y.Opens, ⊤ ≤ j₀ ⁻¹ᵁ U ∧
    (∀ a, ∃ s, evalSection2 j₀ U s = a) ∧ ∀ x ∈ U, x ∈ Set.range j₀ := by
  have h : ⊤ ≤ j₀ ⁻¹ᵁ (j₀ ''ᵁ ⊤) := (j₀.preimage_image_eq ⊤).ge
  refine ⟨j₀ ''ᵁ ⊤, h, fun a => ⟨(j₀.appIso ⊤).inv ((Scheme.ΓSpecIso (.of S)).inv a), ?_⟩,
    fun _ ⟨y, _, e⟩ => ⟨y, e⟩⟩
  rw [evalSection2, dite_eq_left h, ← Scheme.Hom.appIso_hom']
  simp

theorem section_value_locally_fraction (h : Spec (.of S) ⟶ Y) {Ω : Type} [Field Ω] {z₀ : S →+* Ω}
    (h0 : ⊤ ≤ (Affine.specMap5 z₀ ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) : ∃ f g : S, z₀ f ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] (z : S →+* Ω'), z f ≠ 0 →
        ⊤ ≤ (Affine.specMap5 z ≫ h) ⁻¹ᵁ V ∧
          evalSection2 (Affine.specMap5 z ≫ h) V s = z g / z f := by
  obtain ⟨f, h1, h2⟩ := Affine.exists_basic_open_neighborhood (V.2.preimage h.continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω)) (h0 (Set.mem_univ _))
  have h3 : ⊤ ≤ (Affine.specMap5 (algebraMap S (Localization.Away f)) ≫ h) ⁻¹ᵁ V :=
    fun x _ => h2 _ fun e =>
    x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨g, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f)
    (evalSection2 (Affine.specMap5 (algebraMap S (Localization.Away f)) ≫ h) V s)
  refine ⟨f ^ (k + 1), g * f, ?_, fun Ω' _ z hz => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  · replace hz : z f ≠ 0 := fun e => hz (by simp [e])
    have c := IsLocalization.Away.lift_comp (S := Localization.Away f) f (g := z) hz.isUnit
    obtain ⟨h4, h5⟩ := section_value_comp_specMap h3 (IsLocalization.Away.lift f hz.isUnit)
    rw [← Category.assoc, ← Affine.spec_map_comp, c] at h4 h5
    refine ⟨h4, ?_⟩
    have := congrArg (IsLocalization.Away.lift f hz.isUnit) e
    simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at this
    rw [h5, map_mul, map_pow, ← this, _root_.mul_assoc, ← pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

variable {F E : Type} [Field F] [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem differentiableAt_div_zero {a b : E → ℂ} (ha : DifferentiableAt ℂ a 0)
    (hb : DifferentiableAt ℂ b 0)
    (h : b 0 ≠ 0) : DifferentiableAt ℂ (fun x => a x / b x) 0 := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv h)

theorem section_value_differentiableAt_zero (h : Spec (.of S) ⟶ Y) {Z : E → S →+* ℂ}
    (hDataZ : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) (h0 : ⊤ ≤ (Affine.specMap5 (Z 0) ≫ h) ⁻¹ᵁ V)
    (s : Γ(Y, V)) : (∀ᶠ x in 𝓝 0, ⊤ ≤ (Affine.specMap5 (Z x) ≫ h) ⁻¹ᵁ V) ∧
      DifferentiableAt ℂ (fun x => evalSection2 (Affine.specMap5 (Z x) ≫ h) V s) 0 := by
  obtain ⟨f, g, h1, h2⟩ := section_value_locally_fraction h h0 s
  have := (hDataZ f).continuousAt.eventually_ne h1
  exact ⟨this.mono fun x hx => (h2 ℂ _ hx).1,
    (differentiableAt_div_zero (hDataZ g) (hDataZ f) h1).congr_of_eventuallyEq
    (this.mono fun x hx => (h2 ℂ _ hx).2)⟩

theorem section_fderiv_linear_combination {o : S →+* F} {i : F →+* S} {t : Fin n → S} (H : ∀ a,
    HasDifferentialExpansion o i t a 0 0)
    (h : Spec (.of S) ⟶ Y) (h0 : ⊤ ≤ (Affine.specMap5 o ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Z : E → S →+* ℂ), Z 0 = e.comp o → (∀ x q, Z x (i q) = e q) →
      (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) →
      fderiv ℂ (fun x => evalSection2 (Affine.specMap5 (Z x) ≫ h) V s) 0 =
        ∑ l, e (c l) • fderiv ℂ (fun x => Z x (t l)) 0 := by
  obtain ⟨f, g, h1, h2⟩ := section_value_locally_fraction h h0 s
  obtain ⟨c, hc⟩ := H f
  obtain ⟨c', hc'⟩ := H g
  refine ⟨(o f)⁻¹ • (c' - (o g / o f) • c), fun e E _ _ Z z0 hOneLeZ2 topGram => ?_⟩
  have n0 : Z 0 f ≠ 0 := by rw [z0]; exact (map_ne_zero e).2 h1
  have ne := (topGram f).continuousAt.eventually_ne n0
  obtain ⟨D, d1, d2⟩ := exists_derivation_of_point_family hOneLeZ2 topGram
  have d := differentiableAt_div_zero (topGram g) (topGram f) n0
  have k : fderiv ℂ (fun x => Z x g) 0 = fderiv ℂ (fun x => Z x g / Z x f * Z x f) 0 :=
    EventuallyEq.fderiv_eq (ne.mono fun x hx => (div_mul_cancel₀ _ hx).symm)
  rw [z0] at d1
  rw [fderiv_fun_mul d (topGram f), ← d2, ← d2, hc e _ D d1, hc' e _ D d1, ← sub_eq_iff_eq_add',
    ← inv_smul_eq_iff₀ n0] at k
  rw [EventuallyEq.fderiv_eq (ne.mono fun x hx => (h2 ℂ _ hx).2), ← k, z0]
  simp only [← d2, map_zero, zero_add, smul_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    map_mul, map_inv₀, map_sub, map_div₀, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, RingHom.comp_apply]

end

variable {F : Type} [Field F] {n : ℕ}

structure StandardEtaleChart (A : AbelianVariety4 F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [isAlgebraic_of_separating_polynomial : Algebra (MvPolynomial (Fin n) F) S]
  [expTower : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [intervalProjection2 : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : Complex.specOverField F S ⟶ A.X
  [vanishing4 : IsOpenImmersion (Complex.underlyingSchemeHom θ)]
  o : S →ₐ[F] F
  one : 1 = Complex.specOverMap2 o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ Complex.underlyingSchemeHom θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, evalSection2 (Complex.underlyingSchemeHom θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (Complex.underlyingSchemeHom θ)

attribute [instance] StandardEtaleChart.ring StandardEtaleChart.alg StandardEtaleChart.isAlgebraic_of_separating_polynomial StandardEtaleChart.expTower StandardEtaleChart.intervalProjection2
    StandardEtaleChart.vanishing4

theorem exists_standard_etale_chart (A : AbelianVariety4 F) : ∃ n, Nonempty (StandardEtaleChart A n) := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ :=
    Complex.exists_affine_chart_at_field_point (1 : Complex.specOverField F F ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : Complex.underlyingSchemeHom θ ≫ A.X.hom = Affine.specMap5 (algebraMap F R) := Over.w θ
  have h1 : Smooth (Affine.specMap5 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  have : IsOpenImmersion (Complex.underlyingSchemeHom (Complex.specOverMap2 (IsScalarTower.toAlgHom F R
    (Localization.Away f)) ≫ θ)) :=
    inferInstanceAs (IsOpenImmersion (Affine.specMap5 (algebraMap R (Localization.Away f)) ≫
      Complex.underlyingSchemeHom θ))
  obtain ⟨U, h2, h3, h4⟩ :=
    exists_open_of_affine_open_immersion2 (Complex.underlyingSchemeHom (Complex.specOverMap2
      (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ))
  refine ⟨n, ⟨⟨Localization.Away f, Complex.specOverMap2 (IsScalarTower.toAlgHom F R _) ≫ θ,
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_, U, h2, h3, h4⟩⟩⟩
  rw [hw, ← Category.assoc, ← Complex.spec_over_map_comp]
  congr 2
  ext a
  simp

theorem isDomain_of_nonempty_affine_open (A : AbelianVariety4 F) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left)
    [IsOpenImmersion θ] (x : Spec (.of R)) : IsDomain R :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Nonempty (Spec (.of R)) := ⟨x⟩
  (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion θ)

section
variable {S : Type} [CommRing S] [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
  [IsScalarTower F (MvPolynomial (Fin n) F) S] [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]

theorem trdeg_localization_away [IsDomain S] {f : S} (h : f ≠ 0) :
    Algebra.trdeg F (Localization.Away f) = n := by
  have : FaithfulSMul (MvPolynomial (Fin n) F) S := inferInstance
  have alg : Algebra.IsAlgebraic (MvPolynomial (Fin n) F) S := ⟨fun a => by
    obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
    have hi : ∀ q : Polynomial (MvPolynomial (Fin n) F),
        IsAlgebraic (MvPolynomial (Fin n) F) (Polynomial.aeval P.x q) := fun q =>
      IsIntegral.isAlgebraic (adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩
        (Polynomial.aeval_mem_adjoin_singleton _ _))
    obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    rw [← map_pow, mul_comm] at hp
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (by
      rw [map_pow]; exact (P.hasMap.2.pow k).ne_zero)) (hi _) (hp ▸ hi p)⟩
  have hfNe : Submonoid.powers f ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_localization hfNe
  have : FaithfulSMul S (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hfNe)
  have := IsLocalization.isAlgebraic (Localization.Away f) (Submonoid.powers f)
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero,
    ← trdeg_add_eq F (MvPolynomial (Fin n) F), trdeg_eq_zero (R := MvPolynomial _ _), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

theorem num_coordinates_le_ringKrullDim (o : S →ₐ[F] F) : (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) F) S
  have := RingHom.ker_isPrime o
  have : ((RingHom.ker o).under (MvPolynomial (Fin n) F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (o.comp (IsScalarTower.toAlgHom F _ _)).toRingHom
      fun r => ⟨_, (o.comp (IsScalarTower.toAlgHom F _ _)).commutes r⟩
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_ne_top o))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    ((RingHom.ker o).under (MvPolynomial (Fin n) F)), height_maximal_mv_polynomial]
  exact_mod_cast le_self_add

end

theorem StandardEtaleChart.affine_open_ringKrullDim_le {A : AbelianVariety4 F} (C : StandardEtaleChart A n) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left) [IsOpenImmersion θ] (y : Spec (.of R)) :
    ringKrullDim R ≤ n := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have x : Spec (.of C.S) := Affine.specMap5 C.o.toRingHom (IsLocalRing.closedPoint F)
  have := isDomain_of_nonempty_affine_open A (Complex.underlyingSchemeHom C.θ) x
  obtain ⟨a, ha⟩ := Affine.exists_spec_map (θ ≫ A.X.hom)
  let _ := a.toAlgebra
  have := isDomain_of_nonempty_affine_open A θ y
  have h1 : LocallyOfFiniteType (Affine.specMap5 a) := ha ▸ inferInstance
  have : Algebra.FiniteType F R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  obtain ⟨_, ⟨q, rfl⟩, h3⟩ := nonempty_preirreducible_inter
    (Complex.underlyingSchemeHom C.θ).isOpenEmbedding.isOpen_range θ.isOpenEmbedding.isOpen_range ⟨_, x,
      rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨f, h4, h5⟩ := Affine.exists_basic_open_neighborhood (S := C.S)
    (θ.isOpenEmbedding.isOpen_range.preimage (Complex.underlyingSchemeHom C.θ).continuous) h3
  have hfNe : f ≠ 0 := fun e => h4 (e ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hfNe)
  obtain ⟨w, hw⟩ :=
    Affine.factor_through_affine_open θ
    (Affine.specMap5 (algebraMap C.S (Localization.Away f)) ≫ Complex.underlyingSchemeHom C.θ) (by
    rintro _ ⟨x, rfl⟩
    exact h5 _ fun e => x.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f)))
  obtain ⟨u, -, hu⟩ :=
    Complex.exists_alg_hom_factorization (X := A.X) (Over.homMk θ ha : Complex.specOverField F R ⟶ A.X)
    (P := Complex.specOverMap2 (IsScalarTower.toAlgHom F C.S (Localization.Away f)) ≫ C.θ) hw
  have im : IsOpenImmersion (Affine.specMap5 w ≫ θ) := hw ▸ inferInstance
  have : IsOpenImmersion (Affine.specMap5 w) := IsOpenImmersion.of_comp _ θ
  have inj : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero R,
      ← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    exact (Affine.specMap5 w).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  exact ring_krull_dim_le_of_trdeg_le2 (K := F) ((trdeg_le_of_injective u (funext hu ▸ inj)).trans_eq
    (trdeg_localization_away hfNe))

theorem StandardEtaleChart.dimension_eq2 {A : AbelianVariety4 F} (C : StandardEtaleChart A n) : dimension2 A = n := by
  have e : topologicalKrullDim A.X.left = n := by
    refine le_antisymm ?_ ((num_coordinates_le_ringKrullDim C.o).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
        (Complex.underlyingSchemeHom C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z => ?_
    obtain ⟨x, hx⟩ := Z.2.nonempty
    obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := x) trivial
    obtain ⟨Z', hDataZ⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
      θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
    rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
      congrArg Subtype.val hDataZ, θ.isOpenEmbedding.coheight_map]
    exact (Order.coheight_le_krullDim Z').trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.affine_open_ringKrullDim_le θ y))
  rw [dimension2, e]
  rfl

theorem exists_jacobian_chart_of_dimension (A : AbelianVariety4 F) : Nonempty (StandardEtaleChart A (dimension2 A)) := by
  obtain ⟨n, ⟨C⟩⟩ := exists_standard_etale_chart A
  exact C.dimension_eq2 ▸ ⟨C⟩

end ArithBounds.AbelianVariety2
