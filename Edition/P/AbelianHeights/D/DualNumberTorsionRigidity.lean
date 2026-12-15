/- Reading edition
Shows that scaling a tangent point by a natural number gives its corresponding group power
and uses invertible scaling to rule out nontrivial torsion.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace Tangent2

open IsLocalRing

lemma spec_local_equiv_precomp {X : Scheme.{0}} {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B]
    (π : A ⟶ B) [IsLocalHom π.hom] (f : Spec A ⟶ X) :
    SpecToEquivOfLocalRing X B (Spec.map π ≫ f) =
      ⟨f (closedPoint A), Scheme.stalkClosedPointTo f ≫ π, by
        rw [CommRingCat.hom_comp]; infer_instance⟩ := by
  rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma spec_ext_of_jointly_injective {X : Scheme.{0}} {A B₁ B₂ : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B₁]
    [IsLocalRing B₂] (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) [IsLocalHom π₁.hom] [IsLocalHom π₂.hom]
    (hπ : ∀ a b : A, π₁ a = π₁ b → π₂ a = π₂ b → a = b) {f g : Spec A ⟶ X}
    (h₁ : Spec.map π₁ ≫ f = Spec.map π₁ ≫ g) (h₂ : Spec.map π₂ ≫ f = Spec.map π₂ ≫ g) :
    f = g := by
  have e₁ := congrArg (SpecToEquivOfLocalRing X B₁) h₁
  have e₂ := congrArg (SpecToEquivOfLocalRing X B₂) h₂
  rw [spec_local_equiv_precomp, spec_local_equiv_precomp, SpecToEquivOfLocalRing_eq_iff] at e₁ e₂
  obtain ⟨hx, k₁⟩ := e₁
  obtain ⟨_, k₂⟩ := e₂
  apply (SpecToEquivOfLocalRing X A).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx, ?_⟩
  ext a
  apply hπ
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₁
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₂
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h

variable (k K : Type) [CommRing k] [Field K] [Algebra k K]

instance instLocalRingSquareZeroPair : IsLocalRing (TrivSqZeroExt K (K × K)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
    by_cases h : x.fst = 0 <;> simp [h]

abbrev squareZeroMap {M N : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
    [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] (f : M →ₗ[K] N) :
    TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N :=
  (TrivSqZeroExt.map f).restrictScalars k

section maps

variable {M N P : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] [AddCommGroup P] [Module K P]
  [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P] [IsScalarTower k K P]

lemma square_zero_map_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) : (squareZeroMap k K g).comp (squareZeroMap k K f) = squareZeroMap k K (g ∘ₗ f) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma square_zero_map_id : squareZeroMap k K (LinearMap.id : M →ₗ[K] M) = AlgHom.id k _ :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma square_zero_map_zero : squareZeroMap k K (0 : M →ₗ[K] N) =
    (TrivSqZeroExt.inlAlgHom k K N).comp (TrivSqZeroExt.fstHom k K M) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

instance instLocalHomSquareZeroMap (f : M →ₗ[K] N) :
    IsLocalHom ((squareZeroMap k K f : TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N) :
      TrivSqZeroExt K M →+* TrivSqZeroExt K N) :=
  ⟨fun x hx => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end maps

lemma specMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    specMap2 (χ.comp ψ) = specMap2 χ ≫ specMap2 ψ := by
  ext1
  simp [specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma spec_map_id {R : Type} [CommRing R] [Algebra k R] : specMap2 (AlgHom.id k R) = 𝟙 _ := by
  ext1
  simp [specMap2]

lemma square_zero_pair_point_ext {X : Over (Spec (.of k))} {f g : spec k (TrivSqZeroExt K (K × K)) ⟶ X}
    (h₁ : specMap2 (squareZeroMap k K (LinearMap.fst K K K)) ≫ f = specMap2 (squareZeroMap k K (LinearMap.fst K K K)) ≫ g)
    (h₂ : specMap2 (squareZeroMap k K (LinearMap.snd K K K)) ≫ f = specMap2 (squareZeroMap k K (LinearMap.snd K K K)) ≫ g) :
    f = g := by
  ext1
  let π₁ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((squareZeroMap k K (LinearMap.fst K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  let π₂ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((squareZeroMap k K (LinearMap.snd K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  have i₁ : IsLocalHom π₁.hom := instLocalHomSquareZeroMap k K _
  have i₂ : IsLocalHom π₂.hom := instLocalHomSquareZeroMap k K _
  refine spec_ext_of_jointly_injective π₁ π₂ ?_ ?_ ?_
  · intro a b ha hb
    have e₁ := congrArg TrivSqZeroExt.fst ha
    have e₂ := congrArg TrivSqZeroExt.snd ha
    have e₃ := congrArg TrivSqZeroExt.snd hb
    simp [π₁, π₂] at e₁ e₂ e₃
    exact TrivSqZeroExt.ext e₁ (Prod.ext e₂ e₃)
  · have h := congrArg CommaMorphism.left h₁
    simp only [specMap2, Over.comp_left, Over.homMk_left] at h
    exact h
  · have h := congrArg CommaMorphism.left h₂
    simp only [specMap2, Over.comp_left, Over.homMk_left] at h
    exact h

lemma pull {X : Over (Spec (.of k))} {M N P : Type} [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [Module k M] [IsScalarTower k K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [Module k N] [IsScalarTower k K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P]
    [IsScalarTower k K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P) (v : spec k (TrivSqZeroExt K M) ⟶ X) :
    specMap2 (squareZeroMap k K g) ≫ specMap2 (squareZeroMap k K f) ≫ v = specMap2 (squareZeroMap k K (g ∘ₗ f)) ≫ v := by
  rw [← Category.assoc, ← specMap_comp, square_zero_map_comp]

section point

variable {k K} (G : GroupScheme2 k) (v : spec k (DualNumber K) ⟶ G.X)

lemma specMap_squareZero_id_comp : specMap2 (squareZeroMap k K (LinearMap.id : K →ₗ[K] K)) ≫ v = v := by
  rw [square_zero_map_id, spec_map_id, Category.id_comp]

variable (hWitness : specMap2 (TrivSqZeroExt.fstHom k K K) ≫ v = 1)
include hWitness

lemma pull_zero_eq_one : specMap2 (squareZeroMap k K (0 : K →ₗ[K] K)) ≫ v = 1 := by
  rw [square_zero_map_zero, specMap_comp, Category.assoc, hWitness, MonObj.comp_one]

lemma add (c d : K) : specMap2 (squareZeroMap k K ((c + d) • LinearMap.id : K →ₗ[K] K)) ≫ v =
    (specMap2 (squareZeroMap k K (c • LinearMap.id : K →ₗ[K] K)) ≫ v) *
      (specMap2 (squareZeroMap k K (d • LinearMap.id : K →ₗ[K] K)) ≫ v) := by
  have key : specMap2 (squareZeroMap k K (LinearMap.prod LinearMap.id LinearMap.id)) ≫ v =
      (specMap2 (squareZeroMap k K (LinearMap.inl K K K)) ≫ v) *
        (specMap2 (squareZeroMap k K (LinearMap.inr K K K)) ≫ v) := by
    apply square_zero_pair_point_ext
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.fst K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.fst K K K ∘ₗ LinearMap.inl K K K = LinearMap.id := by ext; simp
      have e₃ : LinearMap.fst K K K ∘ₗ LinearMap.inr K K K = 0 := by ext; simp
      rw [e₁, e₂, e₃, specMap_squareZero_id_comp, pull_zero_eq_one G v hWitness, _root_.mul_one]
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.snd K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.snd K K K ∘ₗ LinearMap.inl K K K = 0 := by ext; simp
      have e₃ : LinearMap.snd K K K ∘ₗ LinearMap.inr K K K = LinearMap.id := by ext; simp
      rw [e₁, e₂, e₃, specMap_squareZero_id_comp, pull_zero_eq_one G v hWitness, _root_.one_mul]
  have h := congrArg
    (specMap2 (squareZeroMap k K (LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) : K × K →ₗ[K] K)) ≫ ·)
    key
  simp only [MonObj.comp_mul, pull] at h
  have f₁ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id = (c + d) • (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [add_smul]
  have f₂ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inl K K K =
      c • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  have f₃ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inr K K K =
      d • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  rwa [f₁, f₂, f₃] at h

lemma pow (n : ℕ) : specMap2 (squareZeroMap k K ((n : K) • LinearMap.id : K →ₗ[K] K)) ≫ v = v ^ n := by
  induction n with
  | zero => simpa using pull_zero_eq_one G v hWitness
  | succ n ih => rw [Nat.cast_succ, add G v hWitness, ih, one_smul, specMap_squareZero_id_comp, pow_succ]

end point

end Tangent2

theorem tangent_torsion_eq_one : Tangent2 := by
  intro k K _ _ _ G n v hn hWitness hCond
  have h := Tangent2.pow G v hWitness n
  rw [hCond] at h
  have e : ((n : K)⁻¹ • LinearMap.id) ∘ₗ ((n : K) • LinearMap.id) = (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [hn]
  rw [← Tangent2.specMap_squareZero_id_comp G v, ← e, ← Tangent2.pull, h, MonObj.comp_one]

end ArithmeticCore.AbelianHeights2.ArtinSchreier
