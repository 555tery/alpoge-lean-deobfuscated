/- Reading edition
Descends multihomogeneous laws through Galois extensions, constructs geometrically
integral proper schemes from projective equations, and characterizes theta images using
homogeneous equations and dense torsion.
-/

import P.ExplicitBounds.A.AnalyticityFromComplexLineDerivatives
import P.ExplicitBounds.A.AnalyticProjectiveMultihomogeneousLaws
import P.ExplicitBounds.G.GradedQuotientProjectiveCharts

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial

theorem exists_galois_trace_spanning_family2 (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω]
    (C : Finset Ω) : ∃ (L : IntermediateField k Ω) (_ : Fintype (L ≃ₐ[k] L))
      (s : (L ≃ₐ[k] L) → Ω ≃ₐ[k] Ω), (∀ z ∈ C, z ∈ L) ∧
      (∀ z : L, ∃ y, algebraMap k Ω y = ∑ q, s q z) ∧ ∃ q, (∀ z : L, s q z = z) ∧
      ∀ v, v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t) := by
  classical
  let L := (FiniteGaloisIntermediateField.adjoin k (C : Set Ω)).toIntermediateField
  have e : ∀ (q : L ≃ₐ[k] L) (z : L), q.liftNormal Ω z = q z := fun q => q.liftNormal_commutes Ω
  refine ⟨L, inferInstance, fun q => q.liftNormal Ω,
    fun z hz => FiniteGaloisIntermediateField.subset_adjoin k _ hz, fun z => ⟨Algebra.trace k L z,
      ?_⟩,
    1, e 1, fun v => ?_⟩
  · simpa [e] using congrArg (algebraMap L Ω) (trace_eq_sum_automorphisms (K := k) z)
  by_contra c
  obtain ⟨l, relativeMass, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun k =>
    c (Submodule.eq_top_iff'.1 k v))
  let χ : (L ≃ₐ[k] L) → L →* Ω := fun q => (L.val : L →* Ω).comp (q : L →* L)
  have inj : Function.Injective χ := fun q q' e => AlgEquiv.ext fun z =>
    Subtype.ext (DFunLike.congr_fun e z)
  refine relativeMass ((Pi.basisFun Ω _).ext fun q => Eq.trans (by simp) (Fintype.linearIndependent_iff.1
    ((linearIndependent_monoidHom L Ω).comp χ inj) (fun q => l (Pi.single q 1)) (funext fun z =>
      ?_) q))
  have := LinearMap.mem_ker.1 (hl (Submodule.subset_span ⟨z, rfl⟩))
  beta_reduce at this
  rw [← (Pi.basisFun Ω _).sum_repr fun q : L ≃ₐ[k] L => q.liftNormal Ω z, map_sum] at this
  simpa [χ, e, mul_comm] using this

theorem multihomogeneous_laws_galois_descent {k Ω α J κ : Type} [Field k] [Field Ω] [Algebra k Ω]
    [IsGalois k Ω] [Finite κ]
    {ι : J → Type} {x : α → ∀ j, ι j → Ω} {y : α → κ → Ω}
    (h : hasMultihomogeneousLaws (RingHom.id Ω) x y) (hg : ∀ (g : Ω ≃ₐ[k] Ω) a, ∃ b,
      (∀ j, ∃ c : Ω, c ≠ 0 ∧ (fun i => g (x b j i)) = c • x a j) ∧
        ∃ c : Ω, (fun i => g (y b i)) = c • y a) : hasMultihomogeneousLaws (algebraMap k Ω) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, hDecomp44⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, s, h₁, tr, q₀, e₁, sp⟩ :=
    exists_galois_trace_spanning_family2 k (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  choose tr hStepError using tr
  let I := L ≃ₐ[k] L
  let V : I → α → κ → Ω := fun q a i =>
    eval₂ (s q : Ω →+* Ω) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k Ω) (fun t => x a t.1 t.2)
      (mapSupportedCoeffs (fun z => if h : z ∈ L then tr (t * ⟨z, h⟩) else 0) (p i)) =
      ∑ q : I, V q a i * s q t := fun t a i => by
    rw [eval2_map_supported_coeffs]
    simp only [V, eval₂_eq, dite_eq_left (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hStepError, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [IntermediateField.coe_mul, map_mul]
    change _ = s q _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * s q t ≠ 0 := by
    by_contra! H
    have : ∀ v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t), ∑ q, V q a₀ i * v q = 0 :=
      fun v hWitness => by
        induction hWitness using Submodule.span_induction with
        | mem v hWitness => exact hWitness.elim fun t e => e ▸ H t
        | zero => simp
        | add _ _ _ _ a b => simp [mul_add, Finset.sum_add_distrib, a, b]
        | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
            ← Finset.mul_sum, a, mul_zero]
    refine hi (Eq.trans ?_ (by simpa [Pi.single_apply] using this _ (sp (Pi.single q₀ 1)) :
      V q₀ a₀ i = 0))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e₁ ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : Ω, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, hWitness⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := hDecomp44 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * (s q u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left (s q : Ω →+* Ω) (RingHom.id Ω) (fun t => x b t.1 t.2) (p i)
    have e3 := eval2_smul_multihomogeneous (s q : Ω →+* Ω) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (multidegree_prod_ne_zero d c0), mul_assoc]
    exact (e2.trans e3).symm.trans (congrArg _ (congrFun hWitness i))
  refine ⟨fun i => mapSupportedCoeffs _ (p i), d, fun i => weighted_homogeneous_map_coeffs2 _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * s q t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

theorem exists_base_field_vanishing_generators {ι L Ω : Type} [Field L] [Field Ω] (ε : Ω →+* L)
    (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι Ω), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → Ω, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace Ω L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k Ω G ι : Type} [Field k] [Field Ω] [Algebra k Ω] {x : G → ι → Ω}

variable (k x) in
noncomputable def projectiveVanishingIdeal : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × Ω => eval₂Hom (algebraMap k Ω) (z.2 • x z.1))

theorem mem_projectiveVanishingIdeal_iff {p : MvPolynomial ι k} :
    p ∈ projectiveVanishingIdeal k x ↔ ∀ a (c : Ω), eval₂ (algebraMap k Ω) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

theorem homogeneousComponent_mem_vanishing [Infinite Ω] {p : MvPolynomial ι k}
    (h : p ∈ projectiveVanishingIdeal k x) (n : ℕ) :
    homogeneousComponent n p ∈ projectiveVanishingIdeal k x := by
  refine mem_projectiveVanishingIdeal_iff.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k Ω) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← mem_projectiveVanishingIdeal_iff.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval2_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous i p),
          Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [eval2_smul_of_is_homogeneous (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

variable [IsGalois k Ω] (h : IsIrreducibleProjectiveImage x)
  (scaleChain : ∀ (g : Ω ≃ₐ[k] Ω) a, ∃ (b : G) (c : Ω), (fun i => g (x a i)) = c • x b)
include scaleChain

theorem map_eq_zero_of_vanishes_on_cone3 {R : Type} [CommRing R] (τ : MvPolynomial ι Ω →+* R)
    (hτ : ∀ p ∈ projectiveVanishingIdeal k x, τ (map (algebraMap k Ω) p) = 0) {f : MvPolynomial ι Ω}
    (hf : ∀ a (c : Ω), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨L, _, s, h₁, tr, q₀, e₁, sp⟩ := exists_galois_trace_spanning_family2 k f.coeffs
  have m : ∀ d, f.coeff d ∈ L := fun d => by
    by_cases e : f.coeff d = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (coeff_mem_coeffs d e)
  have key : ∀ v ∈ Submodule.span Ω (Set.range fun (t : L) q => s q t),
      τ (∑ q, C (v q) * map (s q : Ω →+* Ω) f) = 0 := fun v hWitness => by
    induction hWitness using Submodule.span_induction with
    | mem v hWitness =>
      obtain ⟨t, rfl⟩ := hWitness
      obtain ⟨p, hp⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k Ω)
        (x := ∑ q, C (s q t) * map (s q : Ω →+* Ω) f)).2 fun c hc => by
          obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
          simpa [coeff_sum, coeff_map] using tr (t * ⟨_, m d⟩)
      rw [← hp]
      refine hτ p (mem_projectiveVanishingIdeal_iff.2 fun a c => (MvPolynomial.eval_map _ _ _).symm.trans ?_)
      rw [hp, map_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨b, c', e⟩ := scaleChain (s q).symm a
      have := congrArg (s q : Ω →+* Ω) (hf b ((s q).symm c * c'))
      rw [mul_smul, ← e, map_zero, ← eval₂_id, eval₂_comp_left, RingHom.comp_id] at this
      rw [map_mul, MvPolynomial.eval_map]
      refine mul_eq_zero_of_right _ (Eq.trans (congrArg (eval₂ _ · f) (funext fun i => ?_)) this)
      simp
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul c _ _ a => simp only [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, ← Finset.mul_sum,
        map_mul τ, a, mul_zero]
  classical
  have := key _ (sp (Pi.single q₀ 1))
  rwa [Finset.sum_eq_single q₀ (fun q _ e => by simp [e]) (by
    simp), Pi.single_eq_same, C_1, one_mul,
    show map (s q₀ : Ω →+* Ω) f = f from ext _ _ fun d =>
      (coeff_map _ _ _).trans (e₁ ⟨_, m d⟩)] at this

include h

open TensorProduct in
theorem isDomain_baseChange_cone_ring [Nonempty G] {A : Type} [CommRing A] [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔
      p ∈ projectiveVanishingIdeal k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  let ε : Ω →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k Ω) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have hEstimate13 : ∀ a (c : Ω) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 := fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (mem_projectiveVanishingIdeal_iff.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have zilber_pink_of_orthogonal_to_both : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : Ω), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact map_eq_zero_of_vanishes_on_cone3 scaleChain (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp =>
        (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    ‹Nonempty G›.elim fun a => by simpa using hEstimate13 a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := exists_base_field_vanishing_generators ε.toRingHom f
    obtain ⟨T', b1, b2⟩ := exists_base_field_vanishing_generators ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => zilber_pink_of_orthogonal_to_both b1 fun q' hq' => by_contra fun c' =>
      c (zilber_pink_of_orthogonal_to_both a1 fun q hq => (h.exists_torsion_mul_eval_ne_zero q q' fun a c => ?_).resolve_right c')
    have := hEstimate13 a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (b2 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_proper_integral_projective_model2 [Finite ι] [Nonempty G] [Infinite Ω] :
    ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : ProjectiveCoordinateCover X ι)
        (θ : (specOver3 (algebraMap k Ω) ⟶ X) ≃ G),
      (∀ P, c.HasProjectiveCoords P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : specOver3 e ⟶ X, c.HasProjectiveCoords P.left y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Ω) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔ p ∈ projectiveVanishingIdeal k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (projectiveVanishingIdeal k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (homogeneousComponent_mem_vanishing ((z _).1 e) n)
  obtain ⟨_⟩ := graded_algebra_of_homogeneous_kernel3 hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := isDomain_baseChange_cone_ring h scaleChain hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (specMap3 (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := isDomain_baseChange_cone_ring h scaleChain hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → Ω, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have periodPoints2 : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : specOver3 e ⟶ projOver2 _, (projCoordinateCover g hπ).HasProjectiveCoords P.left y) ↔
        ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k Ω) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (exists_proj_point_iff_kernel_vanishes g hπ hk e hy).trans (forall₃_congr fun p d hp =>
      imp_congr_left
      ((z p).trans (mem_projectiveVanishingIdeal_iff.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [eval2_smul_of_is_homogeneous hp, H, mul_zero]⟩)))
  choose P hP using fun a => (periodPoints2 _ (algebraMap k Ω) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (projCoordinateCover g hπ).exists_projective_coords_of_local_ring Q.left
    have one_le_y : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have hyPos : y ≠ 0 := fun e => one_le_y.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ :=
      h.closed y hyPos fun f hf => map_eq_zero_of_vanishes_on_cone3 scaleChain (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (exists_proj_point_iff_kernel_vanishes g hπ hk _ one_le_y).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, ProjectiveCoordinateCover.HasProjectiveCoords.ext _ ((ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul hyPos), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := ‹Nonempty G›
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, proper_proj_of_surjective g hπ,
    geometrically_integral_proj _ (variable_image_mem_degree_one g j) fun e => hj.ne_zero ?_,
    projCoordinateCover g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, periodPoints2⟩
  · simpa using mem_projectiveVanishingIdeal_iff.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end ArithBounds.ThetaAlgebraization

end

section
open ArithBounds.IsDecidableDiophantine ArithBounds.HolomorphicDivision
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory Matrix MvPolynomial
variable {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι] {e : k →+* ℂ} {Λ : AddSubgroup E} {X : E → ι → ℂ}
open Filter Topology

theorem theta_smul_scalar_ne_zero (h : ThetaParametrization e Λ X) {z : E} {c : ℂ} {y : ι →
    ℂ} (k : X z = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (k.trans (zero_smul _ _))

theorem ThetaParametrization.torsion_preimage_dense (h : ThetaParametrization e Λ X) :
    Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨C, c1, c2⟩ := h.exists_compact
  obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (R / ε))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨w, hWidthBound, hNotMemRange⟩ := c2 (n • z)
  refine ⟨z - (n : ℝ)⁻¹ • w, ⟨n, by exact_mod_cast n0.ne', ?_⟩, ?_⟩
  · rwa [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (_ • w), smul_inv_smul₀ n0.ne']
  · rw [dist_self_sub_right, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ n0]
    exact (hR w hWidthBound).trans_lt ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn))

theorem ThetaParametrization.additionLawsExistIff (h : ThetaParametrization e Λ X) {J : Type} [Fintype J] (T : (J → E) →L[ℂ] E)
    (hT : ∀ z, (∀ j, z j ∈ Λ) → T z ∈ Λ) :
    hasMultihomogeneousLaws e (fun (z : J → E) j => X (z j)) fun z => X (T z) := by
  have a1 : ∀ j, AnalyticOnNhd ℂ (fun z : J → E => X (z j)) Set.univ := fun j =>
    analytic_on_nhd_of_differentiable_on isOpen_univ
      (h.diff.comp (differentiable_apply j)).differentiableOn
  have R := multihomogeneous_laws_of_local_lifts (U := Set.univ) (ι := fun _ : J => ι) (g := fun j (z : J →
    E) => X (z j))
    (f := fun z => X (T z)) ⟨isOpen_univ, isPreconnected_univ, a1, fun u _ j => h.ne _, by
      obtain ⟨C, c1, c2⟩ := h.exists_compact
      choose w hWidthBound hNotMemRange using c2
      exact ⟨_, isCompact_univ_pi fun _ => c1, Set.subset_univ _, fun u _ =>
        ⟨fun j => w (u j), fun j _ => hWidthBound _, fun j => (h.inj _ _).2 (hNotMemRange _)⟩⟩, fun u _ t k => by
      funext j
      obtain ⟨c, hc⟩ := k j
      rw [show fderiv ℂ (fun z : J → E => X (z j)) u = _ from
        ((h.diff (u j)).hasFDerivAt.comp u (hasFDerivAt_apply j u)).fderiv] at hc
      exact h.vanishing4 _ _ c hc⟩
    (fun u _ u' _ k N hN => by
      have : Tendsto (fun w => w + (u - u')) (𝓝 u') (𝓝 u) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine (this.eventually hN).mono fun w hw => ⟨_, hw, fun j => (h.inj _ _).2 ?_⟩
      simpa using (h.inj _ _).1 (k j))
    (analytic_on_nhd_of_differentiable_on isOpen_univ (h.diff.comp T.differentiable).differentiableOn)
    (fun u _ => h.ne _) fun u _ u' _ k => (h.inj _ _).2 (by
      rw [← map_sub]
      exact hT _ fun j => (h.inj _ _).1 (k j))
  intro a₀
  obtain ⟨p, d, p1, p2, hDecomp44⟩ := R ⟨a₀, trivial⟩
  obtain ⟨B, l, π, l1, routing_lower_bound, routing_index_count_le_two_pow_T, routing_cost_le_q_mul_overflow⟩ :=
    exists_coeff_projections (σ := Σ _ : J, ι) e
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.1 p2
  obtain ⟨b, hb⟩ := not_forall.1 (mt (routing_cost_le_q_mul_overflow (p k₀) _) h₀)
  have hHomogeneous15 : ∀ k, IsWeightedHomogeneous (fun s : Σ _ : J, ι => Finsupp.single s.1 1) (π b (p k)) d :=
    fun k m hm => p1 k fun c => hm (by rw [routing_lower_bound, c, map_zero])
  refine ⟨fun k => π b (p k), d, hHomogeneous15, Function.ne_iff.2 ⟨k₀, hb⟩, fun a => ?_⟩
  have key : ∀ k k', eval₂ e (fun s => X (a s.1) s.2) (π b (p k)) * X (T a) k' =
      eval₂ e (fun s => X (a s.1) s.2) (π b (p k')) * X (T a) k := fun k k' => by
    have c1 : ∀ s : Σ _ : J, ι, Continuous fun a : J → E => X (a s.1) s.2 := fun s =>
      (continuous_apply s.2).comp (h.diff.continuous.comp (continuous_apply s.1))
    have c2 : ∀ k, Continuous fun a : J → E => X (T a) k := fun k =>
      (continuous_apply k).comp (h.diff.continuous.comp T.continuous)
    refine congrFun (((continuous_eval2_2 e c1 _).mul (c2 k')).ext_on
      (dense_pi Set.univ fun _ _ => h.torsion_preimage_dense)
      ((continuous_eval2_2 e c1 _).mul (c2 k)) fun a ha => ?_) a
    choose n n0 hn using fun j => ha j trivial
    choose c x hx using fun j => h.alg _ _ (n0 j) (hn j)
    obtain ⟨c', y, hy⟩ := h.alg (T a) (∏ j, n j) (Finset.prod_ne_zero_iff.2 fun j _ => n0 j) (by
      rw [← map_nsmul]
      refine hT _ fun j => ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      rw [hm, mul_comm, Pi.smul_apply, mul_smul]
      exact Λ.nsmul_mem (hn j) m)
    obtain ⟨r, hr⟩ := hDecomp44 ⟨a, trivial⟩
    have c0 := fun j => theta_smul_scalar_ne_zero h (hx j)
    obtain ⟨t, t0, ht⟩ :=
      exists_common_eval_scaling (ι := fun _ => ι) (RingHom.id ℂ) c0 d
    obtain ⟨t', -, ht'⟩ := exists_common_eval_scaling (ι := fun _ => ι) e c0 d
    have e1 : ∀ k, t * eval (fun s => e (x s.1 s.2)) (p k) = r * (c' * e (y k)) := fun k => by
      have := congrFun hr k
      simp only [hx, hy, Pi.smul_apply, smul_eq_mul] at this
      rw [← this, ht _ _ (p1 k)]
      rfl
    have e2 : e (y k') * eval (fun s => e (x s.1 s.2)) (p k) =
        e (y k) * eval (fun s => e (x s.1 s.2)) (p k') :=
      mul_left_cancel₀ t0 (by linear_combination e (y k') * e1 k - e (y k) * e1 k')
    have e3 := congrArg (fun z => e (l b z)) e2
    simp only [l1, ← routing_index_count_le_two_pow_T, map_mul] at e3
    simp only [Pi.mul_apply, hx, hy, Pi.smul_apply, smul_eq_mul]
    rw [ht' _ _ (hHomogeneous15 k), ht' _ _ (hHomogeneous15 k'), eval2_mapped_values e fun s : Σ _ : J, ι =>
      x s.1 s.2,
      eval2_mapped_values e fun s : Σ _ : J, ι => x s.1 s.2]
    linear_combination t' * c' * e3
  obtain ⟨k', hk⟩ := Function.ne_iff.1 (h.ne (T a))
  exact ⟨eval₂ e (fun s => X (a s.1) s.2) (π b (p k')) / X (T a) k', funext fun k => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ hk]⟩

theorem ThetaParametrization.exists_smul_of_homogeneous_equations (h : ThetaParametrization e Λ X) {y : ι →
    ℂ} (hy : y ≠ 0) (k : ∀ (p : MvPolynomial ι k) d,
    p.IsHomogeneous d → (∀ z, eval₂ e (X z) p = 0) → eval₂ e y p = 0) :
    ∃ (z : E) (c : ℂ), y = c • X z := by
  have C : AnalyticConeFamily Set.univ X :=
    ⟨isOpen_univ, isPreconnected_univ,
    analytic_on_nhd_of_differentiable_on isOpen_univ h.diff.differentiableOn, fun u _ => h.ne u, by
    obtain ⟨C, c1, c2⟩ := h.exists_compact
    exact ⟨C, c1, Set.subset_univ _, fun u _ => (c2 u).imp fun w k => ⟨k.1, (h.inj _ _).2 k.2⟩⟩,
    fun u _ => h.vanishing4 u⟩
  obtain ⟨B, l, π, -, routing_lower_bound, routing_index_count_le_two_pow_T, routing_cost_le_q_mul_overflow⟩ := exists_coeff_projections (σ := ι) e
  refine (C.exists_point_of_zariski_closure hy fun P hP => ?_).imp fun _ k => k.2
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d hd => routing_cost_le_q_mul_overflow _ _ fun b => ?_
  have q0 := homogeneousComponent_isHomogeneous d P
  have hHomogeneous15 : (π b (homogeneousComponent d P)).IsHomogeneous d :=
    fun m hm => q0 fun c => hm (by rw [routing_lower_bound, c, map_zero])
  refine k _ d hHomogeneous15 fun z => congrFun ((continuous_eval2_2 e (fun i =>
    (continuous_apply i).comp
    h.diff.continuous) _).ext_on h.torsion_preimage_dense continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨c, x, hx⟩ := h.alg z n n0 hn
  have : ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial i (eval (X z) (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← hP z trivial t, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (eval2_smul_homogeneous (RingHom.id ℂ) t _
        (homogeneousComponent_isHomogeneous i P)).symm
  have e1 := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    ite_eq_left hd,
    Polynomial.coeff_zero] at e1
  have e2 := eval2_smul_homogeneous (RingHom.id ℂ) c (fun i => e (x i)) q0
  rw [← hx] at e2
  have e3 : eval (fun i => e (x i)) (homogeneousComponent d P) = 0 :=
    (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left
      (pow_ne_zero _ (theta_smul_scalar_ne_zero h hx))
  change eval₂ e (X z) _ = 0
  rw [hx, eval2_smul_homogeneous e c _ hHomogeneous15, eval2_mapped_values, routing_index_count_le_two_pow_T, e3,
    map_zero, map_zero, mul_zero]

theorem ThetaParametrization.exists_torsion_mul_eval_ne_zero2 (h : ThetaParametrization e Λ X) {p q : MvPolynomial ι ℂ}
    (hp : ∃ (z : E) (c : ℂ), eval (c • X z) p ≠ 0)
    (hq : ∃ (z : E) (c : ℂ), eval (c • X z) q ≠ 0) : ∃ (z : E) (n : ℕ) (c : ℂ), n ≠ 0 ∧ n • z ∈ Λ ∧
      eval (c • X z) (p * q) ≠ 0 := by
  by_contra! n
  obtain ⟨z, c, h1⟩ := hp
  obtain ⟨z', c', h2⟩ := hq
  have c1 : ∀ (c : ℂ) (s : ι), Differentiable ℂ fun z => (c • X z) s := fun c s =>
    (differentiable_pi.1 h.diff s).const_smul c
  have k : ∀ (c : ℂ) z, eval (c • X z) (p * q) = 0 := fun c z => by
    have c2 : Continuous fun z => eval (c • X z) (p * q) :=
      continuous_eval2_2 (RingHom.id ℂ) (g := fun z => c • X z) (fun s =>
        (c1 c s).continuous) (p * q)
    exact congrFun (c2.ext_on h.torsion_preimage_dense (continuous_const (y := (0 : ℂ)))
      fun z ⟨m, m0, hm⟩ => n z m c m0 hm) z
  have d : ∀ r : MvPolynomial ι ℂ, AnalyticOnNhd ℂ
      (fun t : ℂ => eval ((c + t * (c' - c)) • X (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (by
      have : ∀ s, Differentiable ℂ fun t : ℂ => ((c + t * (c' - c)) • X (z + t • (z' - z))) s :=
        fun s => by
          have := differentiable_pi.1 h.diff s
          simp only [Pi.smul_apply, smul_eq_mul]
          exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))
      simp only [eval_eq]
      exact Differentiable.fun_sum fun m _ => (Differentiable.fun_finsetProd
        fun i _ => (this i).fun_pow _).const_mul _)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← map_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

end ArithBounds.ThetaAlgebraization

end
