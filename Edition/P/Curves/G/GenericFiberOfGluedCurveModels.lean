/- Reading edition
Identifies generic fibers of integral closure charts and their overlap by localization,
then constructs the corresponding pullback of the glued curve model.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace GluedModelGenericFiber

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def IsGenericFiber (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def genericFiberProjection {R : Subalgebra O K} {S : Subalgebra F K} (h : IsGenericFiber R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem is_localization_of_clear_denominators {R : Subalgebra O K} {S : Subalgebra F K} (h : IsGenericFiber R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (genericFiberProjection h).toAlgebra := by
  let _ : Algebra R S := (genericFiberProjection h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem expTower {R : Subalgebra O K} {S : Subalgebra F K} (h : IsGenericFiber R S) :
    @IsScalarTower R S K (genericFiberProjection h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (genericFiberProjection h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem spec_is_pullback_of_localization {R : Subalgebra O K} {S : Subalgebra F K} (h : IsGenericFiber R S) :
    IsPullback (spec (genericFiberProjection h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (genericFiberProjection h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := is_localization_of_clear_denominators h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem adjoin_generic_fiber (ψ : K) : IsGenericFiber (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem mem_closure_iff_is_integral {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ integralClosureAdjoin R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [integralClosureAdjoin, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem closure_generic_fiber (ψ : K) : IsGenericFiber (integralClosureAdjoin O ψ) (integralClosureAdjoin F ψ) := by
  have hs := adjoin_generic_fiber (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (genericFiberProjection hs).toAlgebra
  have := expTower hs
  have := is_localization_of_clear_denominators hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_closure_iff_is_integral] at hx
    change x ∈ integralClosureAdjoin F ψ
    rw [mem_closure_iff_is_integral]
    exact hx.tower_top
  · rw [mem_closure_iff_is_integral] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [mem_closure_iff_is_integral, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem closure_sup_generic_fiber (hA : IntegralClosureOverlap) (φ : K) (hφ : φ ≠ 0) :
    IsGenericFiber (integralClosureAdjoin O φ ⊔ integralClosureAdjoin O φ⁻¹) (integralClosureAdjoin F φ ⊔ integralClosureAdjoin F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := closure_generic_fiber (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem spec_map_comp_of_pointwise_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem spec_sup_left_over_base {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_map_comp_of_pointwise_eq]; rfl

theorem spec_sup_right_over_base {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_map_comp_of_pointwise_eq]; rfl

theorem generic_fiber_sup_left_commutes {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : IsGenericFiber R₁ S₁)
    (hW : IsGenericFiber (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (genericFiberProjection h₁) =
      spec (genericFiberProjection hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq]; rfl

theorem generic_fiber_sup_right_commutes {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : IsGenericFiber R₂ S₂)
    (hW : IsGenericFiber (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (genericFiberProjection h₂) =
      spec (genericFiberProjection hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_map_comp_of_pointwise_eq, spec_map_comp_of_pointwise_eq]; rfl

theorem chart2 {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : IsGenericFiber R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (genericFiberProjection h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := spec_is_pullback_of_localization h
  refine ⟨pullback.lift (spec (genericFiberProjection h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem exists_generic_fiber_pullback (hA : IntegralClosureOverlap) (φ : K) (G : Auxiliary3 O φ) (hφ : φ ≠ 0) :
    ∃ (G' : Auxiliary3 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have hcLe3 := closure_generic_fiber (O := O) φ
  have hBEstimate2 := closure_generic_fiber (O := O) φ⁻¹
  have sigma_mem := closure_sup_generic_fiber (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := chart2 G.t hcLe3 G.a G.leftComp
  obtain ⟨b', hb, hb'⟩ := chart2 G.t hBEstimate2 G.b G.rightComp
  have ad_decomp := spec_is_pullback_of_localization sigma_mem
  have hPullback6 := IsPullback.of_right (h₁₂ := spec (algebraMap F (integralClosureAdjoin F φ)))
    (h₂₂ := spec (algebraMap O (integralClosureAdjoin O φ)))
    (by rw [spec_sup_left_over_base, spec_sup_left_over_base]; exact ad_decomp.flip) (generic_fiber_sup_left_commutes hcLe3 sigma_mem) (spec_is_pullback_of_localization hcLe3).flip
  have ResidueVector := hPullback6.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := integralClosureAdjoin F φ) (b := integralClosureAdjoin F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := integralClosureAdjoin F φ) (b := integralClosureAdjoin F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        generic_fiber_sup_left_commutes hcLe3 sigma_mem, generic_fiber_sup_right_commutes hBEstimate2 sigma_mem, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', spec_sup_left_over_base, spec_sup_right_over_base]
  have top := IsPullback.of_right (h₁₂ := spec (genericFiberProjection hBEstimate2)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [generic_fiber_sup_right_commutes hBEstimate2 sigma_mem, ha.w]; exact ResidueVector.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.openImmersionLeft,
    MorphismProperty.of_isPullback hb.flip G.openImmersionRight,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end GluedModelGenericFiber

theorem generic_fiber_of_glued_model : GenericFiberOfAuxiliaryBounds := by
  intro hA F K _ _ _ O φ G hφ
  exact GluedModelGenericFiber.exists_generic_fiber_pullback hA φ G hφ

end ArithmeticCore.SmoothCurveData
