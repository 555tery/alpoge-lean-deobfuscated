/- Reading edition
Defines when a subalgebra over R localizes to one over its fraction field, verifies it for
adjoined elements and integral closures, and deduces pullback squares of affine models.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.Surfaces
open CategoryTheory SmoothCurveData AlgebraicGeometry Limits
variable {R F K : Type} [CommRing R] [IsDomain R] [Field F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra F K]
  [Algebra R K] [IsScalarTower R F K]

def IsFractionFieldBaseChange (S : Subalgebra R K) (S' : Subalgebra F K) : Prop :=
  S ≤ S'.restrictScalars R ∧ ∀ z ∈ S', ∃ r : R, r ≠ 0 ∧ algebraMap R K r * z ∈ S

def IsFractionFieldBaseChange.inclusionHom2 {S : Subalgebra R K} {S' : Subalgebra F K} (h : IsFractionFieldBaseChange S S') : S →+* S' :=
  S.val.toRingHom.codRestrict S' fun z => h.1 z.2

theorem IsFractionFieldBaseChange.is_localization_of_clearing_denominators {S : Subalgebra R K} {S' : Subalgebra F K} (h : IsFractionFieldBaseChange S S') : letI := h.inclusionHom2.toAlgebra
    IsLocalization ((nonZeroDivisors R).map (algebraMap R S)) S' := by
  let := h.inclusionHom2.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, r, hr, rfl⟩
    have : algebraMap S S' (algebraMap R S r) = algebraMap F S' (algebraMap R F r) :=
      Subtype.ext (IsScalarTower.algebraMap_apply R F K r)
    rw [this]
    exact (IsLocalization.map_units F ⟨r, hr⟩).map _
  · obtain ⟨r, hrZeroCond, hr⟩ := h.2 z z.2
    exact ⟨(⟨_, hr⟩, ⟨_, r, mem_nonZeroDivisors_of_ne_zero hrZeroCond, rfl⟩), Subtype.ext (mul_comm _ _)⟩
  · have e' : (a : K) = b := congrArg (fun z : S' => (z : K)) e
    rw [Subtype.ext e']

theorem IsFractionFieldBaseChange.is_pullback_spec_inclusion {S : Subalgebra R K} {S' : Subalgebra F K} (h : IsFractionFieldBaseChange S S') :
    IsPullback (spec h.inclusionHom2) (spec (algebraMap F S')) (spec (algebraMap R S)) (spec (algebraMap R F)) := by
  let := h.inclusionHom2.toAlgebra
  have := h.is_localization_of_clearing_denominators
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (algebraMap R S)
    (algebraMap F S') (RingHom.ext fun r => Subtype.ext (IsScalarTower.algebraMap_apply R F K r).symm)
    (nonZeroDivisors R))

theorem adjoin_generic_fiber2 (φ : K) : IsFractionFieldBaseChange (Algebra.adjoin R {φ}) (Algebra.adjoin F {φ}) := by
  refine ⟨Algebra.adjoin_le (Algebra.subset_adjoin (R := F)), fun z hz => ?_⟩
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin hy⟩
  | algebraMap a =>
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) a
    refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply R F K, ← map_mul, mul_comm, h, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add y w _ _ hy hw =>
    obtain ⟨r, hrZeroCond, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero hrZeroCond s0, ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem _ s) hr) (mul_mem (Subalgebra.algebraMap_mem _ r) hs) using 1
    rw [map_mul]; ring
  | mul y w _ _ hy hw =>
    obtain ⟨r, hrZeroCond, hr⟩ := hy
    obtain ⟨s, s0, hs⟩ := hw
    refine ⟨r * s, mul_ne_zero hrZeroCond s0, ?_⟩
    convert mul_mem hr hs using 1
    rw [map_mul]; ring

theorem IsFractionFieldBaseChange.int {S : Subalgebra R K} {S' : Subalgebra F K} (h : IsFractionFieldBaseChange S S') (z : K) :
    (_root_.IsIntegral S z → _root_.IsIntegral S' z) ∧
      (_root_.IsIntegral S' z → ∃ r : R, r ≠ 0 ∧ _root_.IsIntegral S (algebraMap R K r * z)) := by
  let := h.inclusionHom2.toAlgebra
  have := h.is_localization_of_clearing_denominators
  have : IsScalarTower S S' K := .of_algebraMap_eq fun _ => rfl
  refine ⟨fun hz => hz.tower_top, fun hz => ?_⟩
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    ((nonZeroDivisors R).map (algebraMap R S)) (Rₘ := S') z hz
  obtain ⟨r, hr, e⟩ := m.2
  refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
  rwa [Submonoid.smul_def, ← e, algebraMap_smul, Algebra.smul_def] at hm

omit [IsDomain R] in
theorem mem_closure_iff_is_integral4 (φ z : K) : z ∈ integralClosureAdjoin R φ ↔ _root_.IsIntegral (Algebra.adjoin R {φ}) z := Iff.rfl

theorem closure_generic_fiber2 (φ : K) : IsFractionFieldBaseChange (integralClosureAdjoin R φ) (integralClosureAdjoin F φ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [Subalgebra.mem_restrictScalars, mem_closure_iff_is_integral4]
    exact ((adjoin_generic_fiber2 φ).int z).1 ((mem_closure_iff_is_integral4 φ z).1 hz)
  · simp only [mem_closure_iff_is_integral4] at hz ⊢
    exact ((adjoin_generic_fiber2 φ).int z).2 hz

theorem is_fraction_field_base_change_sup_closure (hA : IntegralClosureOverlap) {φ : K} (h0 : φ ≠ 0) :
    IsFractionFieldBaseChange (integralClosureAdjoin R φ ⊔ integralClosureAdjoin R φ⁻¹) (integralClosureAdjoin F φ ⊔ integralClosureAdjoin F φ⁻¹) := by
  refine ⟨sup_le (fun z hz => le_sup_left (a := integralClosureAdjoin F φ) ((closure_generic_fiber2 (R := R) φ).1 hz))
    fun z hz => le_sup_right (b := integralClosureAdjoin F φ⁻¹) ((closure_generic_fiber2 (R := R) φ⁻¹).1 hz), fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := ((hA F K φ h0).1 z).1 hz
  obtain ⟨r, hrZeroCond, hr⟩ := (closure_generic_fiber2 (R := R) φ).2 _ hn
  exact ⟨r, hrZeroCond, ((hA R K φ h0).1 _).2 ⟨n, by rwa [mul_left_comm]⟩⟩

theorem chart2 {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) {φ : K} (a : Spec (.of (integralClosureAdjoin R φ)) ⟶ X)
    (ha : a ≫ t = spec (algebraMap R _)) : ∃ a' : Spec (.of (integralClosureAdjoin F φ)) ⟶ pullback t (spec (algebraMap R F)),
      IsPullback a' (spec (closure_generic_fiber2 φ).inclusionHom2) (pullback.fst _ _) a ∧ a' ≫ pullback.snd _ _ = spec (algebraMap F _) := by
  have h := (closure_generic_fiber2 (R := R) (F := F) φ).is_pullback_spec_inclusion
  refine ⟨pullback.lift (spec (closure_generic_fiber2 φ).inclusionHom2 ≫ a) (spec (algebraMap F _)) (by rw [Category.assoc, ha, h.w]),
    IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback t _).flip, pullback.lift_snd _ _ _⟩
  rw [pullback.lift_snd, ha]
  exact h.flip

omit [IsDomain R] [IsFractionRing R F] in
theorem IsFractionFieldBaseChange.spec_inclusion_commutes {S T : Subalgebra R K} {S' T' : Subalgebra F K} (h : IsFractionFieldBaseChange S S') (h' : IsFractionFieldBaseChange T T') (l : S ≤ T)
    (l' : S' ≤ T') : spec (Subalgebra.inclusion l').toRingHom ≫ spec h.inclusionHom2 =
      spec h'.inclusionHom2 ≫ spec (Subalgebra.inclusion l).toRingHom := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

omit [IsDomain R] in
theorem spec_inclusion_comp_algebra_map {S T : Subalgebra R K} (l : S ≤ T) :
    spec (Subalgebra.inclusion l).toRingHom ≫ spec (algebraMap R S) = spec (algebraMap R T) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl))

theorem exists_integral_closure_model_base_change (hA : IntegralClosureOverlap) {φ : K} (G : Auxiliary3 R φ) (h0 : φ ≠ 0) :
    ∃ (G' : Auxiliary3 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec (algebraMap R F)) := by
  obtain ⟨a, ha, ha'⟩ := chart2 (F := F) G.t G.a G.leftComp
  obtain ⟨b, hb, hb'⟩ := chart2 (F := F) G.t G.b G.rightComp
  have hs := is_fraction_field_base_change_sup_closure (R := R) (F := F) hA h0
  have e1 := (closure_generic_fiber2 φ).spec_inclusion_commutes hs le_sup_left le_sup_left
  have e2 := (closure_generic_fiber2 φ⁻¹).spec_inclusion_commutes hs le_sup_right le_sup_right
  have p1 := IsPullback.of_right (by
    rw [spec_inclusion_comp_algebra_map, spec_inclusion_comp_algebra_map]; exact hs.is_pullback_spec_inclusion.flip) e1 (closure_generic_fiber2 (R := R) (F := F) φ).is_pullback_spec_inclusion.flip
  have p2 := p1.paste_vert G.meet.flip.flip
  refine ⟨⟨_, pullback.snd G.t (spec (algebraMap R F)), a, b,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) ha.flip G.openImmersionLeft,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hb.flip G.openImmersionRight, ?_, ha', hb', ?_⟩, _,
    IsPullback.of_hasPullback _ _⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    rcases G.cover.ge (Set.mem_univ (pullback.fst G.t (spec (algebraMap R F)) z)) with ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback ha z y hy.symm
      exact .inl ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hb z y hy.symm
      exact .inr ⟨w, hw⟩
  · rw [← e2, ← ha.w] at p2
    refine IsPullback.of_bot p2 (pullback.hom_ext ?_ ?_) hb
    · rw [Category.assoc, p2.w, Category.assoc, Category.assoc, hb.w]
    · rw [Category.assoc, Category.assoc, ha', hb', spec_inclusion_comp_algebra_map, spec_inclusion_comp_algebra_map]

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.Surfaces
