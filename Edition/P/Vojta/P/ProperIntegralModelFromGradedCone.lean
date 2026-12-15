/- Reading edition
Constructs a proper integral scheme from an imported model by grading its cone algebra and
identifying the function field through homogeneous fractions.
-/

module
public import Mathlib
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace ArithmeticCore.V.SchemeSetting2

@[reducible] noncomputable def functionFieldAlgebra {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

private theorem proj_isIntegral_of_degree_one (A : Type) [CommRing A] [IsDomain A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (t : A) (ht : t ∈ 𝒜 1)
    (hPos12 : t ≠ 0) : IsIntegral (Proj 𝒜) := by
  have hrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (⊥ : HomogeneousIdeal 𝒜) := by
    intro h
    apply hPos12
    have : t ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 ht one_ne_zero]
    have h2 : t ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal := h this
    simpa using h2
  have hprime : (⊥ : HomogeneousIdeal 𝒜).toIdeal.IsPrime := by
    simpa using (Ideal.isPrime_bot : (⊥ : Ideal A).IsPrime)
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, hprime, hrel⟩
  have : IrreducibleSpace (Proj 𝒜) := by
    have hc : closure ({η} : Set (ProjectiveSpectrum 𝒜)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      rw [← ProjectiveSpectrum.le_iff_mem_closure]
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal 𝒜 η y).mp bot_le
    have hi := (isIrreducible_singleton (x := η)).closure
    rw [hc] at hi
    exact (irreducibleSpace_def _).mpr hi
  have : ∀ x : Proj 𝒜, _root_.IsReduced ((Proj 𝒜).presheaf.stalk x) := fun x => by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have e := (Proj.stalkIso 𝒜 x).commRingCatIsoToRingEquiv
    have : _root_.IsReduced
        (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      isReduced_of_injective
        (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (fun _ _ h => HomogeneousLocalization.val_injective _ h)
    exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced (Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private noncomputable def evalAtOne2 {k A K : Type} [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] (φ : A →ₐ[k] Polynomial K) : A →+* K :=
  (Polynomial.evalRingHom 1).comp φ.toRingHom

private theorem map_eq_monomial_evalAtOne2 {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (hdeg : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) {d : ℕ} {a : A}
    (ha : a ∈ 𝒜 d) : φ a = Polynomial.monomial d (evalAtOne2 φ a) := by
  obtain ⟨c, hc⟩ := hdeg d a ha
  simp [evalAtOne2, hc]

private theorem evalAtOne_ne_zero_of_homogeneous {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (hdeg : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (ha0 : a ≠ 0) : evalAtOne2 φ a ≠ 0 := by
  intro h
  apply ha0
  apply hφ
  rw [map_eq_monomial_evalAtOne2 𝒜 φ hdeg ha, h, map_zero, map_zero]

private noncomputable def awayEvalAtOne {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (evalAtOne2 φ s)) : HomogeneousLocalization.Away 𝒜 s →+* K :=
  (IsLocalization.Away.lift s hs).comp
    (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization.Away s))

private theorem awayEvalAtOne_mk {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (s : A) (hs : IsUnit (evalAtOne2 φ s))
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers s)) :
    awayEvalAtOne 𝒜 φ s hs (HomogeneousLocalization.mk c) =
      evalAtOne2 φ c.num / evalAtOne2 φ c.den := by
  simp only [awayEvalAtOne, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk']
  simp only [RingHom.toMonoidHom_eq_coe, Units.val_inv_eq_inv_val, div_eq_mul_inv,
    mul_eq_mul_left_iff, inv_inj]
  exact Or.inl rfl

private theorem awayEvalAtOne_injective {k A K : Type} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (φ : A →ₐ[k] Polynomial K)
    (hφ : Function.Injective φ) (hdeg : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (s : A) (hs : IsUnit (evalAtOne2 φ s)) : Function.Injective (awayEvalAtOne 𝒜 φ s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  rw [awayEvalAtOne_mk, div_eq_zero_iff] at hz
  have hden : evalAtOne2 φ c.den ≠ 0 := by
    obtain ⟨n, hn⟩ := c.den_mem
    rw [← hn, map_pow]
    exact pow_ne_zero _ hs.ne_zero
  have hnum : (c.num : A) = 0 := by
    apply hφ
    rw [map_eq_monomial_evalAtOne2 𝒜 φ hdeg c.num.2, hz.resolve_right hden, map_zero, map_zero]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, hnum, Localization.mk_zero, HomogeneousLocalization.val_zero]

private theorem restrict_toSpecZero_eq_awayToSection (A : Type) [CommRing A] {σ : Type} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (s : A) {m : ℕ} (hSmooth31 : s ∈ 𝒜 m)
    (hm : 0 < m) (a : 𝒜 0) :
    (Proj 𝒜).presheaf.map (homOfLE le_top : Proj.basicOpen 𝒜 s ⟶ ⊤).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
      Proj.awayToSection 𝒜 s
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) a) := by
  have h1 : (Proj.awayι 𝒜 s hSmooth31 hm).appTop
      ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a)) =
        (Scheme.ΓSpecIso _).inv (HomogeneousLocalization.fromZeroRingHom 𝒜 _ a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Proj.awayι_toSpecZero,
      ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have h2 : ∀ w, (Proj.basicOpenToSpec 𝒜 s).appTop ((Proj.awayι 𝒜 s hSmooth31 hm).appTop w) =
      (Proj.basicOpen 𝒜 s).ι.appTop w := by
    intro w
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Proj.basicOpenIsoSpec_inv_ι,
      ← Category.assoc, ← Proj.basicOpenIsoSpec_hom 𝒜 s hSmooth31 hm, Iso.hom_inv_id,
      Category.id_comp]
  have h3 : ∀ z, (Proj.basicOpenToSpec 𝒜 s).appTop ((Scheme.ΓSpecIso _).inv z) =
      (Proj.basicOpen 𝒜 s).topIso.inv (Proj.awayToSection 𝒜 s z) := by
    intro z
    rw [← CommRingCat.comp_apply, Scheme.Hom.appTop, Proj.basicOpenToSpec_app_top]
    simp
    rfl
  have key := h2 ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv a))
  rw [h1, h3] at key
  have hRatioLe5 := congrArg (Proj.basicOpen 𝒜 s).topIso.hom key
  rw [Iso.inv_hom_id_apply] at hRatioLe5
  rw [hRatioLe5]
  change _ = ((Proj 𝒜).presheaf.map
    (homOfLE (x := (Proj.basicOpen 𝒜 s).ι ''ᵁ ⊤) le_top).op ≫
      (Proj 𝒜).presheaf.map (eqToHom (Proj.basicOpen 𝒜 s).ι_image_top.symm).op) _
  rw [← Functor.map_comp]
  rfl

private theorem proj_function_field_of_graded_embedding (k A K : Type) [Field k] [CommRing A]
    [Algebra k A] [Field K] [Algebra k K] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsIntegral (Proj 𝒜)] (φ : A →ₐ[k] Polynomial K) (hφ : Function.Injective φ)
    (hdeg : ∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c)
    (hgen : ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
      y = (φ a).coeff d / (φ s).coeff d) :
    let := functionFieldAlgebra
      (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))))
    Nonempty ((Proj 𝒜).functionField ≃ₐ[k] K) := by
  intro alg
  obtain ⟨x⟩ : Nonempty (Proj 𝒜) := inferInstance
  obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp x.not_irrelevant_le
  obtain ⟨i, hi⟩ : ∃ i, GradedRing.proj 𝒜 i a ∉ x.asHomogeneousIdeal := by
    by_contra! h
    exact hax ((x.asHomogeneousIdeal.isHomogeneous.mem_iff).mpr h)
  have hiNe : i ≠ 0 := by
    rintro rfl
    rw [(HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha] at hi
    exact hi (zero_mem _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hiNe
  set s := GradedRing.proj 𝒜 (j + 1) a with hsDef2
  have hSmooth31 : s ∈ 𝒜 (j + 1) := by
    rw [hsDef2, GradedRing.proj_apply]
    exact SetLike.coe_mem _
  have hs0 : s ≠ 0 := fun h => hi (h ▸ zero_mem _)
  have hsu : IsUnit (evalAtOne2 φ s) := (evalAtOne_ne_zero_of_homogeneous 𝒜 φ hφ hdeg hSmooth31 hs0).isUnit
  have hxU : x ∈ Proj.basicOpen 𝒜 s := hi
  have : Nonempty (Proj.basicOpen 𝒜 s) := ⟨⟨x, hxU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen (Proj 𝒜) (Proj.basicOpen 𝒜 s)
    (Proj.isAffineOpen_basicOpen 𝒜 s hSmooth31 (Nat.succ_pos j))
  let coordValue := Proj.basicOpenIsoAway 𝒜 s hSmooth31 (Nat.succ_pos j)
  let ψ := awayEvalAtOne 𝒜 φ s hsu
  let g : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) →+* K := ψ.comp coordValue.inv.hom
  have hg : Function.Injective g :=
    (awayEvalAtOne_injective 𝒜 φ hφ hdeg s hsu).comp
      coordValue.commRingCatIsoToRingEquiv.symm.injective
  have hMapPsi2 : ∀ z, g (coordValue.hom z) = ψ z := fun z => by
    simp [g]
  let Φ : (Proj 𝒜).functionField →+* K := IsFractionRing.lift hg
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨d, a', ha', s', hs', hNonzero, rfl⟩ := hgen y
    have hCoeffEq36 : (φ a').coeff d = evalAtOne2 φ a' := by
      rw [map_eq_monomial_evalAtOne2 𝒜 φ hdeg ha', Polynomial.coeff_monomial_same]
    have eval_coordinate_section : (φ s').coeff d = evalAtOne2 φ s' := by
      rw [map_eq_monomial_evalAtOne2 𝒜 φ hdeg hs', Polynomial.coeff_monomial_same]
    have hDerivAux5 : evalAtOne2 φ s' ≠ 0 := eval_coordinate_section ▸ hNonzero
    have hMem17 : a' * s' ^ j ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.mul_mem_graded ha' (SetLike.pow_mem_graded j hs')
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have hMembership2 : s' ^ (j + 1) ∈ 𝒜 (d • (j + 1)) := by
      have := SetLike.pow_mem_graded (j + 1) hs'
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have hden : s ^ d ∈ 𝒜 (d • (j + 1)) := SetLike.pow_mem_graded d hSmooth31
    let hOneLeZ2 : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, hMem17⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    let topGram : HomogeneousLocalization.Away 𝒜 s :=
      HomogeneousLocalization.mk ⟨d • (j + 1), ⟨_, hMembership2⟩, ⟨_, hden⟩, ⟨d, rfl⟩⟩
    refine ⟨algebraMap _ _ (coordValue.hom hOneLeZ2) / algebraMap _ _ (coordValue.hom topGram), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, hMapPsi2, hMapPsi2]
    simp only [ψ, hOneLeZ2, topGram, awayEvalAtOne_mk, map_mul, map_pow]
    rw [hCoeffEq36, eval_coordinate_section]
    have := hsu.ne_zero
    field_simp
    ring
  have hcomm : ∀ r : k, Φ (algebraMap k (Proj 𝒜).functionField r) = algebraMap k K r := by
    intro r
    have h1 : algebraMap k (Proj 𝒜).functionField r =
        algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) _
          (coordValue.hom (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) r))) := by
      rw [Proj.basicOpenIsoAway_hom, ← restrict_toSpecZero_eq_awayToSection A 𝒜 s hSmooth31 (Nat.succ_pos j)]
      have : Nonempty (⊤ : (Proj 𝒜).Opens) := ⟨⟨x, trivial⟩⟩
      change (Proj 𝒜).germToFunctionField ⊤
          ((Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) = _
      have hEstimate20 : (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) =
            (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv (algebraMap k (𝒜 0) r) := by
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
        rfl
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hEstimate20]
      exact ((Proj 𝒜).presheaf.germ_res_apply _ _ _ _).symm
    rw [h1, IsFractionRing.lift_algebraMap, hMapPsi2]
    have hz : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
        (algebraMap k (𝒜 0) r) =
          HomogeneousLocalization.mk ⟨0, algebraMap k (𝒜 0) r, 1, one_mem _⟩ := rfl
    rw [hz, awayEvalAtOne_mk]
    simp [evalAtOne2]
  exact ⟨AlgEquiv.ofBijective { Φ with commutes' := hcomm } ⟨Φ.injective, hsurj⟩⟩

private noncomputable def coneAlgebra {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : ImportedModel k K) : Subalgebra k (Polynomial K) :=
  Algebra.adjoin k (Set.range fun i => Polynomial.monomial 1 (Y.x i))

private noncomputable def coneGrading {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : ImportedModel k K) (d : ℕ) : Submodule k (coneAlgebra Y) :=
  Submodule.comap (coneAlgebra Y).val.toLinearMap
    (LinearMap.range ((Polynomial.monomial d : K →ₗ[K] Polynomial K).restrictScalars k))

section Internal3

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)

private theorem X_mem_coneAlgebra : (Polynomial.X : Polynomial K) ∈ coneAlgebra Y := by
  have h : Polynomial.monomial 1 (Y.x 0) ∈ coneAlgebra Y := Algebra.subset_adjoin ⟨0, rfl⟩
  rwa [Y.x_zero, Polynomial.monomial_one_one_eq_X] at h

private theorem monomial_coeff_mem_coneAlgebra {p : Polynomial K} (hp : p ∈ coneAlgebra Y)
    (d : ℕ) : Polynomial.monomial d (p.coeff d) ∈ coneAlgebra Y := by
  induction hp using Algebra.adjoin_induction generalizing d with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      simpa [Polynomial.algebraMap_apply] using (coneAlgebra Y).algebraMap_mem c
    · simp
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add, map_add]
    exact add_mem (hp d) (hq d)
  | mul p q _ _ hp hq =>
    rw [Polynomial.coeff_mul, map_sum]
    refine sum_mem fun x hx => ?_
    obtain ⟨i, j⟩ := x
    have hx' : i + j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    subst hx'
    rw [← Polynomial.monomial_mul_monomial]
    exact mul_mem (hp i) (hq j)

private theorem coeff_zero_mem_range {p : Polynomial K} (hp : p ∈ coneAlgebra Y) :
    p.coeff 0 ∈ (algebraMap k K).range := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Polynomial.coeff_monomial]
    simp
  | algebraMap c =>
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
    exact ⟨c, rfl⟩
  | add p q _ _ hp hq =>
    rw [Polynomial.coeff_add]
    exact add_mem hp hq
  | mul p q _ _ hp hq =>
    rw [Polynomial.mul_coeff_zero]
    exact mul_mem hp hq

private theorem exists_monomial_mem_coneAlgebra {r : K}
    (hr : r ∈ Algebra.adjoin k (Set.range Y.x)) :
    ∃ D, Polynomial.monomial D r ∈ coneAlgebra Y := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  | algebraMap c =>
    refine ⟨0, ?_⟩
    have := (coneAlgebra Y).algebraMap_mem c
    rwa [Polynomial.algebraMap_apply, ← Polynomial.monomial_zero_left] at this
  | add p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨D₁ + D₂, ?_⟩
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (X_mem_coneAlgebra Y) _)
    · rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (X_mem_coneAlgebra Y) _)
  | mul p q _ _ hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    exact ⟨D₁ + D₂, by rw [← Polynomial.monomial_mul_monomial]; exact mul_mem h₁ h₂⟩

private instance coneGradedMonoid : SetLike.GradedMonoid (coneGrading Y) where
  one_mem := ⟨1, by simp⟩
  mul_mem := by
    rintro m n p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    change _ = (p : Polynomial K) * (q : Polynomial K)
    have ha' : Polynomial.monomial m a = (p : Polynomial K) := ha
    have hb' : Polynomial.monomial n b = (q : Polynomial K) := hb
    simp only [LinearMap.restrictScalars_apply]
    rw [← ha', ← hb', Polynomial.monomial_mul_monomial]

private theorem coeff_eq_zero_of_mem_coneGrading {n : ℕ} {p : coneAlgebra Y}
    (hp : p ∈ coneGrading Y n) {i : ℕ} (hi : i ≠ n) : (p : Polynomial K).coeff i = 0 := by
  obtain ⟨c, hc⟩ := hp
  have hc' : Polynomial.monomial n c = (p : Polynomial K) := hc
  rw [← hc', Polynomial.coeff_monomial]
  simp [Ne.symm hi]

private theorem coneGrading_iSupIndep : iSupIndep (coneGrading Y) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hKer : (⨆ (j : ℕ) (_ : j ≠ n), coneGrading Y j) ≤
      LinearMap.ker
        ((Polynomial.lcoeff K n).restrictScalars k ∘ₗ (coneAlgebra Y).val.toLinearMap) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    simpa [LinearMap.mem_ker] using coeff_eq_zero_of_mem_coneGrading Y hx (Ne.symm hj)
  have hpn : (p : Polynomial K).coeff n = 0 := by
    simpa [LinearMap.mem_ker] using hKer hp'
  have hp0 : (p : Polynomial K) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using coeff_eq_zero_of_mem_coneGrading Y hp hi
  exact Subtype.ext (by simpa using hp0)

private theorem coneGrading_iSup_eq_top : (⨆ n : ℕ, coneGrading Y n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hsum : p = ∑ i ∈ (p : Polynomial K).support,
      (⟨Polynomial.monomial i ((p : Polynomial K).coeff i),
        monomial_coeff_mem_coneAlgebra Y p.2 i⟩ : coneAlgebra Y) :=
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

private theorem coneGrading_isInternal : DirectSum.IsInternal (coneGrading Y) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (coneGrading Y)).2
    ⟨coneGrading_iSupIndep Y, coneGrading_iSup_eq_top Y⟩

private noncomputable instance coneGradedAlgebra : GradedAlgebra (coneGrading Y) where
  __ := coneGradedMonoid Y
  decompose' := (Equiv.ofBijective _ (coneGrading_isInternal Y)).symm
  left_inv := (Equiv.ofBijective _ (coneGrading_isInternal Y)).apply_symm_apply
  right_inv := (Equiv.ofBijective _ (coneGrading_isInternal Y)).symm_apply_apply

end Internal3

private theorem exists_graded_cone_model (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : ImportedModel k K) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
      (_ : GradedAlgebra 𝒜), Algebra.FiniteType (𝒜 0) A ∧
      Function.Bijective (algebraMap k (𝒜 0)) ∧ (∃ t ∈ 𝒜 1, t ≠ 0) ∧
      ∃ φ : A →ₐ[k] Polynomial K, Function.Injective φ ∧
        (∀ d, ∀ a ∈ 𝒜 d, ∃ c : K, φ a = Polynomial.monomial d c) ∧
        ∀ y : K, ∃ d, ∃ a ∈ 𝒜 d, ∃ s ∈ 𝒜 d, (φ s).coeff d ≠ 0 ∧
          y = (φ a).coeff d / (φ s).coeff d := by
  classical
  have hcoe : ∀ c : k, ((algebraMap k (coneGrading Y 0) c : coneAlgebra Y) : Polynomial K) =
      Polynomial.C (algebraMap k K c) := fun c => rfl
  have hfg : (coneAlgebra Y).FG := ⟨Finset.univ.image fun i => Polynomial.monomial 1 (Y.x i), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have hft : Algebra.FiniteType k (coneAlgebra Y) := (Subalgebra.fg_iff_finiteType _).mp hfg
  have hFinrank2 : IsScalarTower k (coneGrading Y 0) (coneAlgebra Y) :=
    IsScalarTower.of_algebraMap_eq fun c => rfl
  have hX1 : (⟨Polynomial.X, X_mem_coneAlgebra Y⟩ : coneAlgebra Y) ∈ coneGrading Y 1 :=
    ⟨1, by simp [Polynomial.monomial_one_one_eq_X]⟩
  refine ⟨coneAlgebra Y, inferInstance, inferInstance, inferInstance, coneGrading Y,
    coneGradedAlgebra Y, ?_,
    ⟨fun a b h => (algebraMap k K).injective (Polynomial.C_injective (by
      rw [← hcoe, ← hcoe, h])), ?_⟩,
    ⟨⟨Polynomial.X, X_mem_coneAlgebra Y⟩, hX1,
      fun h => Polynomial.X_ne_zero (congrArg Subtype.val h)⟩,
    (coneAlgebra Y).val, Subtype.val_injective, ?_, ?_⟩
  · exact Algebra.FiniteType.of_restrictScalars_finiteType k (coneGrading Y 0) (coneAlgebra Y)
  · rintro ⟨p, c, hc⟩
    have hc' : Polynomial.monomial 0 c = (p : Polynomial K) := hc
    have h0 : (p : Polynomial K).coeff 0 ∈ (algebraMap k K).range :=
      coeff_zero_mem_range Y p.2
    obtain ⟨c₀, hc₀⟩ := h0
    refine ⟨c₀, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hc'] at hc₀ ⊢
    simp only [Polynomial.coeff_monomial] at hc₀
    simp only [ite_true] at hc₀
    rw [hcoe, hc₀, Polynomial.monomial_zero_left]
  · rintro d a ⟨c, hc⟩
    exact ⟨c, (hc : Polynomial.monomial d c = (a : Polynomial K)).symm⟩
  · intro y
    have hy : y ∈ IntermediateField.adjoin k (Set.range Y.x) := by
      rw [Y.auxProof]
      trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
    by_cases hs0 : s = 0
    · refine ⟨0, 0, zero_mem _, 1, SetLike.one_mem_graded (coneGrading Y), ?_, ?_⟩
      · simp
      · simp [hs0]
    obtain ⟨D₁, h₁⟩ := exists_monomial_mem_coneAlgebra Y hr
    obtain ⟨D₂, h₂⟩ := exists_monomial_mem_coneAlgebra Y hs
    have h₁' : Polynomial.monomial (D₁ + D₂) r ∈ coneAlgebra Y := by
      rw [← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₁ (pow_mem (X_mem_coneAlgebra Y) _)
    have h₂' : Polynomial.monomial (D₁ + D₂) s ∈ coneAlgebra Y := by
      rw [add_comm, ← Polynomial.monomial_mul_X_pow]
      exact mul_mem h₂ (pow_mem (X_mem_coneAlgebra Y) _)
    refine ⟨D₁ + D₂, ⟨_, h₁'⟩, ⟨r, rfl⟩, ⟨_, h₂'⟩, ⟨s, rfl⟩, ?_, ?_⟩
    · simpa using hs0
    · simp

theorem exists_proper_integral_model (k K : Type) [Field k] [Field K] [Algebra k K]
    (Y : ImportedModel k K) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (_ : IsIntegral X), IsProper f ∧
      letI := functionFieldAlgebra f; Nonempty (X.functionField ≃ₐ[k] K) := by
  obtain ⟨A, _, _, _, 𝒜, _, hft, h0, ⟨t, ht, hPos12⟩, φ, hφ, hdeg, hgen⟩ :=
    exists_graded_cone_model k K Y
  have := proj_isIntegral_of_degree_one A 𝒜 t ht hPos12
  let e : k ≃+* 𝒜 0 := RingEquiv.ofBijective (algebraMap k (𝒜 0)) h0
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    have : CommRingCat.ofHom (algebraMap k (𝒜 0)) = e.toCommRingCatIso.hom := rfl
    rw [this]
    infer_instance
  exact ⟨Proj 𝒜, Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))),
    inferInstance, inferInstance, proj_function_field_of_graded_embedding k A K 𝒜 φ hφ hdeg hgen⟩

end ArithmeticCore.V.SchemeSetting2
