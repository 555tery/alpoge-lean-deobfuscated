/- Reading edition
Studies the tensor comparison map k ⊗_A S → T, showing derivations vanish when it is
unramified, extend when it is étale, and that vanishing derivations force generically
torsion Kähler differentials.
-/

import P.SurfaceInequalities.D.DerivationsUnderEtaleAndUnramifiedMaps

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.bmy_inequality_of_estimates
open standard_node_properties
open scoped TensorProduct
set_option linter.unusedSectionVars false

theorem exists_annihilator_of_linear_maps_zero {S M K : Type} [CommRing S] [AddCommGroup M] [Module S M] [Module.Finite S M] [Field K] [Algebra S K]
    (h : ∀ φ : M →ₗ[S] K, φ = 0) : ∃ s, algebraMap S K s ≠ 0 ∧ ∀ m : M, s • m = 0 := by
  let p : PrimeSpectrum S := ⟨RingHom.ker (algebraMap S K), RingHom.ker_isPrime _⟩
  have hp : p ∉ Module.support S M := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    intro hn
    have := p.isPrime
    let ι : p.asIdeal.ResidueField →ₐ[S] K := Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId S K) le_rfl
      fun x hx => IsUnit.mk0 _ hx
    obtain ⟨v, hWitness⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[S] M)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero p.asIdeal.ResidueField hWitness
    have h0 := h (ι.toLinearMap ∘ₗ (ψ.restrictScalars S) ∘ₗ TensorProduct.mk S _ M 1)
    have h1 : ψ = 0 := by
      ext m
      exact (map_eq_zero_iff ι ι.toRingHom.injective).mp congr($h0 m)
    exact hψ (by rw [h1]; rfl)
  rw [Module.mem_support_iff_of_finite] at hp
  obtain ⟨s, h1, h2⟩ := SetLike.not_le_iff_exists.mp hp
  exact ⟨s, h2, Module.mem_annihilator.mp h1⟩

theorem exists_kaehler_annihilator_of_derivations_zero {R S K : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Field K]
    [Algebra S K] [Algebra R K] [IsScalarTower R S K] (h : ∀ D : Derivation R S K, D = 0) :
    ∃ s, algebraMap S K s ≠ 0 ∧ ∀ m : Ω[S⁄R], s • m = 0 :=
  exists_annihilator_of_linear_maps_zero fun _ => (KaehlerDifferential.linearMapEquivDerivation R S).injective ((h _).trans (map_zero _).symm)

theorem exists_finite_evaluation_test {K V B : Type} [Field K] [AddCommGroup V] [Module K V] [Inhabited B] {n : ℕ} (e : V →ₗ[K] Fin n → K)
    (he : Function.Injective e) (ev : B → Module.Dual K V) :
    ∃ s : Fin n → B, ∀ v, (∀ i, ev (s i) v = 0) → ∀ b, ev b v = 0 := by
  have := Module.Finite.of_injective e he
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
  have hn : Module.finrank K (Submodule.span K (Set.range ev)) ≤ n := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Subspace.dual_finrank_eq]
    simpa using LinearMap.finrank_le_finrank_of_injective he
  choose g hg using h1
  refine ⟨fun i => if h : i.1 < _ then g ⟨i.1, h⟩ else default, fun v hWitness b => ?_⟩
  have hb : ev b ∈ Submodule.span K (Set.range f) := h2.ge (Submodule.subset_span ⟨b, rfl⟩)
  refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval K V v))).mpr ?_ hb
  rintro _ ⟨j, rfl⟩
  have := hWitness (j.castLE hn)
  simp only [Fin.val_castLE, j.2, dite_true, hg] at this
  exact this

theorem ker_eq_map_of_unramified_smooth {R N T B : Type} [CommRing R] [CommRing N] [CommRing T] [CommRing B] [IsLocalRing T]
    [IsNoetherianRing T] [Nontrivial B] (p : R →+* N) (f : R →+* T) (g : N →+* B) (ψ : T →+* B)
    (hp : Function.Surjective p) (hψ : Function.Surjective ψ) (e : ψ.comp f = g.comp p) (hf : f.FormallyUnramified)
    (hg : g.FormallySmooth) : RingHom.ker ψ = (RingHom.ker p).map f := by
  have hle : (RingHom.ker p).map f ≤ RingHom.ker ψ := Ideal.map_le_iff_le_comap.mpr fun a ha => by
    change (ψ.comp f) a = 0
    rw [e, RingHom.comp_apply, ha, map_zero]
  refine le_antisymm ?_ hle
  let H : Ideal T := (RingHom.ker p).map f ⊔ RingHom.ker ψ • RingHom.ker ψ
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := RingHom.ker ψ) (IsNoetherian.noetherian _) ?_ ?_
  · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ψ)
  have hH : H ≤ RingHom.ker ψ := sup_le hle Ideal.mul_le_left
  let c : N →+* T ⧸ H := RingHom.liftOfSurjective p hp ⟨(Ideal.Quotient.mk H).comp f, fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem f ha))⟩
  have hc : ∀ a, c (p a) = Ideal.Quotient.mk H (f a) := RingHom.liftOfSurjective_comp_apply _ hp _
  algebraize [f, g, c]
  let r : (T ⧸ H) →ₐ[N] B := ⟨Ideal.Quotient.lift H ψ hH, fun a => by
    obtain ⟨a, rfl⟩ := hp a
    change Ideal.Quotient.lift H ψ hH (c (p a)) = g (p a)
    rw [hc]
    exact congr($e a)⟩
  have hr : Function.Surjective r := fun b => (hψ b).elim fun t ht => ⟨Ideal.Quotient.mk H t, ht⟩
  have hn : IsNilpotent (RingHom.ker (r : (T ⧸ H) →+* B)) := ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mul_mem_mul ha hb))⟩
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id N B) r hr hn
  have hσ : ∀ b, r (σ b) = b := Algebra.FormallySmooth.liftOfSurjective_apply _ r hr hn
  let τ : T →ₐ[R] T ⧸ H := ⟨σ.toRingHom.comp ψ, fun a => by
    change σ ((ψ.comp f) a) = Ideal.Quotient.mk H (f a)
    rw [e, ← hc]
    exact σ.commutes (p a)⟩
  have key := Algebra.FormallyUnramified.lift_unique_of_ringHom (r : (T ⧸ H) →+* B) hn τ (Ideal.Quotient.mkₐ R H)
    (RingHom.ext fun t => hσ (ψ t))
  intro t ht
  refine Ideal.Quotient.eq_zero_iff_mem.mp ((congr($key t)).symm.trans ?_)
  change σ (ψ t) = 0
  rw [ht, map_zero]

section
variable (A k S T : Type) [CommRing A] [CommRing k] [CommRing S] [CommRing T] [Algebra A k] [Algebra A S] [Algebra A T]
  [Algebra k T] [Algebra S T] [IsScalarTower A k T] [IsScalarTower A S T]

def tensorProductMap2 : k ⊗[A] S →ₐ[k] T :=
  Algebra.TensorProduct.lift (Algebra.ofId k T) (IsScalarTower.toAlgHom A S T) fun _ _ => .all _ _

variable {A k S T}

theorem tensor_product_map_tmul (c : k) (s : S) : tensorProductMap2 A k S T (c ⊗ₜ s) = algebraMap k T c * algebraMap S T s := rfl

variable {M : Type} [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M]

theorem derivation_eq_zero_of_tensor_unramified (h : (tensorProductMap2 A k S T).toRingHom.FormallyUnramified) (D : Derivation k T M)
    (hD : ∀ s, D (algebraMap S T s) = 0) : D = 0 := by
  algebraize [(tensorProductMap2 A k S T).toRingHom]
  refine derivation_eq_zero_of_base_vanish (k ⊗[A] S) D fun z => ?_
  induction z with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul c s =>
    change D (tensorProductMap2 A k S T _) = 0
    rw [tensor_product_map_tmul, Derivation.leibniz, hD, D.map_algebraMap, smul_zero, smul_zero, add_zero]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem exists_derivation_extension_of_tensor_etale [Module S M] [Module A M] [IsScalarTower S T M] [IsScalarTower A S M]
    (h : (tensorProductMap2 A k S T).toRingHom.FormallyEtale) (D : Derivation A S M) :
    ∃ D' : Derivation k T M, ∀ s, D' (algebraMap S T s) = D s := by
  algebraize [(tensorProductMap2 A k S T).toRingHom]
  let : Module (k ⊗[A] S) M := Module.compHom M (tensorProductMap2 A k S T).toRingHom
  have e : ∀ (z : k ⊗[A] S) (m : M), z • m = tensorProductMap2 A k S T z • m := fun _ _ => rfl
  have : IsScalarTower (k ⊗[A] S) T M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (k ⊗[A] S) M := .of_algebraMap_smul fun c m => by rw [e, AlgHom.commutes, algebraMap_smul]
  have e' : ∀ s, tensorProductMap2 A k S T (algebraMap S _ s) = algebraMap S T s := fun s => (tensor_product_map_tmul 1 s).trans (by simp)
  have : IsScalarTower S (k ⊗[A] S) M := .of_algebraMap_smul fun c m => by rw [e, e', algebraMap_smul]
  let E := KaehlerDifferential.tensorKaehlerEquiv A k S (k ⊗[A] S)
  obtain ⟨D', hD⟩ := exists_derivation_extension_etale T ((D.liftKaehlerDifferential.liftBaseChange (k ⊗[A] S) ∘ₗ E.symm.toLinearMap).compDer
    (KaehlerDifferential.D k (k ⊗[A] S)))
  refine ⟨D', fun s => ?_⟩
  rw [← e']
  refine (hD _).trans ?_
  have : E.symm (KaehlerDifferential.D k _ (algebraMap S _ s)) = 1 ⊗ₜ KaehlerDifferential.D A S s := by
    rw [LinearEquiv.symm_apply_eq, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
  simp [this]

theorem exists_mul_dvd_of_flat_base_change [IsNoetherianRing S] {B K : Type} [CommRing B] [Algebra A B] [Module.Flat A B] [Field K] [Algebra T K]
    (π : S →ₐ[A] B) (hπ : Function.Surjective π) (h : (tensorProductMap2 A k S T).toRingHom.Flat) (F : S) (hF : π F = 0)
    (H : ∀ G, π G = 0 → algebraMap S T F ∣ algebraMap S T G) :
    ∃ s, algebraMap T K (algebraMap S T s) ≠ 0 ∧ ∀ G, π G = 0 → F ∣ s * G := by
  algebraize [(tensorProductMap2 A k S T).toRingHom, (algebraMap T K).comp (algebraMap S T), (algebraMap T K).comp (algebraMap A T),
    (algebraMap T K).comp (algebraMap k T)]
  have : IsScalarTower A S K := .of_algebraMap_eq fun a => congrArg (algebraMap T K) (IsScalarTower.algebraMap_apply A S T a)
  have : IsScalarTower A k K := .of_algebraMap_eq fun a => congrArg (algebraMap T K) (IsScalarTower.algebraMap_apply A k T a)
  let I : Ideal S := RingHom.ker π
  have inj := LinearMap.lTensor_injective_of_exact_of_flat π.toLinearMap hπ (I.subtype.restrictScalars A)
    Subtype.val_injective (fun s => ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩) k
  let m : I → (k ⊗[A] S →ₗ[A] k ⊗[A] I) := fun G => ((LinearMap.toSpanSingleton S I G).restrictScalars A).lTensor k
  have hm : ∀ G z, (I.subtype.restrictScalars A).lTensor k (m G z) = z * 1 ⊗ₜ G.1 := fun G z => by
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]
    | tmul c s => simp [m]
  obtain ⟨s, h1, h2⟩ := exists_annihilator_of_linear_maps_zero (S := S) (K := K) (M := I ⧸ Submodule.span S {(⟨F, hF⟩ : I)}) fun φ => by
    ext G
    let ψ := φ ∘ₗ Submodule.mkQ _
    have h0 : ψ ⟨F, hF⟩ = 0 := by
      change φ (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _), map_zero]
    have hψ : ∀ G z, (ψ.restrictScalars A).liftBaseChange k (m G z) = algebraMap T K (tensorProductMap2 A k S T z) * ψ G := fun G z => by
      induction z with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, add_mul]
      | tmul c s =>
        rw [tensor_product_map_tmul, map_mul, mul_assoc]
        simp only [m, LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, LinearMap.coe_restrictScalars,
          LinearMap.toSpanSingleton_apply, map_smul, Algebra.smul_def]
        rfl
    obtain ⟨σ, h3, h4⟩ := exists_clear_denominator_flat (Ideal.span {(1 ⊗ₜ F : k ⊗[A] S)}) (RingHom.ker (algebraMap T K)) (1 ⊗ₜ G.1) 1
      (by simp [RingHom.mem_ker]) (by
        rw [Ideal.map_span, Set.image_singleton, one_mul, Ideal.mem_span_singleton]
        change tensorProductMap2 A k S T _ ∣ tensorProductMap2 A k S T _
        simpa [tensor_product_map_tmul] using H G G.2)
    obtain ⟨τ, h5⟩ := Ideal.mem_span_singleton'.mp h4
    have h6 : m ⟨F, hF⟩ τ = m G σ := inj (by rw [hm, hm, h5])
    have h7 := hψ G σ
    rw [← h6, hψ, h0, mul_zero] at h7
    exact (mul_eq_zero.mp h7.symm).resolve_left h3
  refine ⟨s, h1, fun G hG => ?_⟩
  have := h2 (Submodule.Quotient.mk ⟨G, hG⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, (congrArg Subtype.val ha).symm.trans (mul_comm _ _)⟩

end
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.bmy_inequality_of_estimates
