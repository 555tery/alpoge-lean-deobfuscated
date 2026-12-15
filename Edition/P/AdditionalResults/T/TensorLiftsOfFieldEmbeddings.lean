/- Reading edition
Studies the algebra map F ⊗ₖ K → L built from a k-embedding, proving injectivity, fraction
generation, transcendence basis facts and extension of embeddings to compositum fields
with matching transcendence degree.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.FieldTensorLift
open Set TensorProduct
section FieldTowers
variable {k F K L σ ι : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K]
theorem rescaleUnit {A L' : Type} [CommRing A] [Field L'] (μ : A →+* L) (μ' : A →+* L') (h : Function.Injective μ) (h' : Function.Injective μ') (sj : ∀ z, ∃ x y, z = μ x / μ y) :
    ∃ α : L →+* L', ∀ a, α (μ a) = μ' a := by
  let _i := μ.toAlgebra
  have _i : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 h
  have _i := IsFractionRing.of_field A L sj
  exact ⟨IsFractionRing.lift h', IsFractionRing.lift_algebraMap h'⟩
theorem isAlgebraic_of_adjoin_eq_top2 (A : Subalgebra k K) {S : Set K} (h : IntermediateField.adjoin k S = ⊤) (hS : ∀ x ∈ S, IsAlgebraic A x) : Algebra.IsAlgebraic A K := ⟨fun x => by
  have hx : x ∈ IntermediateField.adjoin k S := h ▸ trivial
  exact IntermediateField.adjoin_induction k (p := fun x _ => IsAlgebraic A x) hS (fun c => isAlgebraic_algebraMap (algebraMap k A c)) (fun _ _ _ _ a b => a.add b) (fun _ _ a => a.inv)
    (fun _ _ _ _ a b => a.mul b) hx⟩
theorem exists_finite_transcendenceBasis_of_fg (h : (⊤ : IntermediateField k K).FG) : ∃ (σ : Type) (_ : Finite σ) (z : σ → K), IsTranscendenceBasis k z := by
  obtain ⟨T, hT⟩ := h
  have _i := isAlgebraic_of_adjoin_eq_top2 (Algebra.adjoin k (T : Set K)) hT fun x hx => isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin k (T : Set K))
  obtain ⟨t, ht, h⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set K)
  exact ⟨t, T.finite_toSet.subset ht, _, h⟩
theorem coeff_eq_zero_of_linearIndependent [CharZero k] [Fintype ι] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (hg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) {ψ : ι → K} (hψ : LinearIndependent k ψ)
    (c : ι → L) (hc : ∀ i, IsIntegral k (c i)) (h : ∑ i, ψ i • c i = 0) (i : ι) : c i = 0 := by
  let E := IntermediateField.adjoin k (range c)
  have _i : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 hc)
  let pb := Field.powerBasisOfFiniteOfSeparable k E
  choose f hDegLt10 hf using fun i => pb.exists_eq_aeval ⟨c i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ia : IsIntegral k (pb.gen : L) := pb.isIntegral_gen.map E.val
  have normExponent := minpoly.monic (ia.tower_top (A := K))
  obtain ⟨q, hFirstProduct, hSecondProduct, hDeltaLe4⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap k K) _).2 fun n => by
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map K (minpoly.monic ia) normExponent (minpoly.dvd_map_of_isScalarTower k K _)) n
    exact IntermediateField.mem_bot.1 (hg _ (hy ▸ IsIntegral.isAlgebraic y.2))) normExponent
  have complexDimension2 : pb.dim ≤ (minpoly K (pb.gen : L)).natDegree := hSecondProduct ▸ pb.dim_le_natDegree_of_root hDeltaLe4.ne_zero (E.val.injective (by
    refine (Polynomial.aeval_algHom_apply E.val pb.gen q).symm.trans (Eq.trans ?_ (map_zero _).symm)
    rw [← Polynomial.aeval_map_algebraMap K, hFirstProduct]
    exact minpoly.aeval K _))
  have hCoeffEq7 : ∀ i, c i = ∑ l : Fin (minpoly K (pb.gen : L)).natDegree, (f i).coeff l • (pb.gen : L) ^ (l : ℕ) := fun i => by
    rw [← Finset.sum_range fun l => (f i).coeff l • (pb.gen : L) ^ l, ← Polynomial.aeval_eq_sum_range' ((hDegLt10 i).trans_le complexDimension2)]
    exact (congrArg E.val (hf i)).trans (Polynomial.aeval_algHom_apply E.val pb.gen _).symm
  have z := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) (pb.gen : L)) (fun l => ∑ i, (f i).coeff l • ψ i) (by
    rw [← h]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hCoeffEq7 i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_assoc, smul_comm])
  rw [hCoeffEq7 i]
  exact Finset.sum_eq_zero fun l _ => by rw [Fintype.linearIndependent_iff.1 hψ (fun i => (f i).coeff l) (z l) i, zero_smul]
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem upper_companion (j : K →ₐ[k] L) (z : σ → K) (B : Subalgebra F L) (h : ∀ i, j (z i) ∈ B) : ∃ f : Algebra.adjoin k (range z) →+* B, Function.Injective f ∧ ∀ a, (f a : L) = j a :=
  have le : Algebra.adjoin k (range z) ≤ (B.restrictScalars k).comap j := Algebra.adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap _ j _).2 ((Subalgebra.mem_restrictScalars k).2 (h i)))
  ⟨(j.toRingHom.comp (Algebra.adjoin k (range z)).val.toRingHom).codRestrict B fun a => show j a.1 ∈ B from (Subalgebra.mem_restrictScalars k).1 ((Subalgebra.mem_comap _ j a.1).1 (le a.2)),
    fun _ _ e => Subtype.ext (j.injective (congrArg Subtype.val e)), fun _ => rfl⟩
theorem curve_valuation_ratio_cases (j : K →ₐ[k] L) {z : σ → K} (hz : IsTranscendenceBasis k z) (h : IntermediateField.adjoin F (range j) = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin F (range (j ∘ z))) L := by
  obtain ⟨f, bounds_pull, hf⟩ := upper_companion j z (Algebra.adjoin F (range (j ∘ z))) fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  exact isAlgebraic_of_adjoin_eq_top2 _ h (forall_mem_range.2 fun a => IsAlgebraic.ringHom_of_comp_eq (S := Algebra.adjoin F (range (j ∘ z))) f j.toRingHom (hz.isAlgebraic.isAlgebraic a) bounds_pull (RingHom.ext hf))
theorem algebraicIndependent_comp_of_trdeg_eq [Finite σ] (j : K →ₐ[k] L) {z : σ → K} (hz : IsTranscendenceBasis k z) (h : IntermediateField.adjoin F (range j) = ⊤) (ht : Algebra.trdeg F L = Algebra.trdeg k K) :
    AlgebraicIndependent F (j ∘ z) := by
  have _i := curve_valuation_ratio_cases j hz h
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F (j ∘ z) (hz.cardinalMk_eq_trdeg.trans ht.symm).le).1
section
variable [Algebra K L] [IsScalarTower k K L] {z : σ → K} (hz : IsTranscendenceBasis k z) (algebraic_independent_generators : AlgebraicIndependent F (algebraMap K L ∘ z))
include hz algebraic_independent_generators
theorem algebraicIndependent_baseChange {t : ι → F} (ht : AlgebraicIndependent k t) : AlgebraicIndependent K (algebraMap F L ∘ t) := by
  have h1 : AlgebraicIndependent k (Sum.elim (algebraMap F L ∘ t) (algebraMap K L ∘ z)) := by
    have := (ht.sumElim_comp algebraic_independent_generators).comp Sum.swap Sum.swap_leftInverse.injective
    rwa [show Sum.elim (algebraMap K L ∘ z) (algebraMap F L ∘ t) ∘ Sum.swap = Sum.elim (algebraMap F L ∘ t) (algebraMap K L ∘ z) from funext fun i => by cases i <;> rfl] at this
  obtain ⟨f, bounds_pull, hf⟩ := upper_companion (IsScalarTower.toAlgHom k K L) z (Algebra.adjoin k (range (algebraMap K L ∘ z))) fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have _i := hz.isAlgebraic
  exact (AlgebraicIndependent.of_ringHom_of_comp_eq f (RingHom.id L) (AlgebraicIndependent.sumElim_iff.1 h1).2 bounds_pull (RingHom.ext hf)).extendScalars K
open MvPolynomial in
theorem spec [CharZero k] [Fintype ι] (hg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) {ψ : ι → K} (hψ : LinearIndependent k ψ) (c : ι → F)
    (h : ∑ i, c i • algebraMap K L (ψ i) = 0) (i : ι) : c i ≠ 1 := by
  intro h1
  let A := Algebra.adjoin k (range c)
  have _i : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range c, rfl⟩)
  obtain ⟨s, g, gi, hSupp⟩ := exists_integral_inj_algHom_of_fg k A
  let t : Fin s → F := fun i => g (X i)
  have ht : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff_injective_aeval, show (aeval t : MvPolynomial (Fin s) k →ₐ[k] F) = A.val.comp g from algHom_ext fun i => aeval_X _ _]
    exact Subtype.val_injective.comp gi
  let φ : MvPolynomial (Fin s) K →ₐ[K] L := aeval (algebraMap F L ∘ t)
  have hInjMap : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 (algebraicIndependent_baseChange hz algebraic_independent_generators ht)
  let _i : Algebra (MvPolynomial (Fin s) K) L := φ.toRingHom.toAlgebra
  let B := integralClosure (MvPolynomial (Fin s) K) L
  have _i := RingHom.ker_isMaximal_of_surjective (constantCoeff : MvPolynomial (Fin s) K →+* K) fun a => ⟨C a, constantCoeff_C _ a⟩
  obtain ⟨Q, mQ, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker (constantCoeff : MvPolynomial (Fin s) K →+* K)) fun p hp => by
    rw [hInjMap ((congrArg Subtype.val (RingHom.mem_ker.1 hp)).trans (map_zero φ).symm)]
    exact zero_mem _
  let _i := Ideal.Quotient.field Q
  let π : MvPolynomial (Fin s) K →+* B ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap _ B)
  have πX : ∀ i, π (X i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (show X i ∈ Ideal.under _ Q from hQ ▸ constantCoeff_X K i)
  let u : A →+* L := (algebraMap F L).comp A.val.toRingHom
  have e1 : φ.toRingHom.comp (map (algebraMap k K)) = u.comp g.toRingHom := ringHom_ext (fun r => by
    show φ (map _ (C r)) = algebraMap F L (A.val (g (algebraMap k _ r)))
    rw [map_C, AlgHom.commutes, AlgHom.commutes, aeval_C, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]) fun i => by
    show φ (map _ (X i)) = _
    rw [map_X, aeval_X]; rfl
  have hB6 : ∀ a, u a ∈ B := fun a => by
    obtain ⟨p, mp, hp⟩ := hSupp a
    refine ⟨p.map (map (algebraMap k K)), mp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (congrArg (fun f => p.eval₂ f (u a)) e1).trans ((Polynomial.hom_eval₂ p _ u a).symm.trans ((congrArg u hp).trans (map_zero u)))
  let γ : A →+* B ⧸ Q := (Ideal.Quotient.mk Q).comp (u.codRestrict B hB6)
  have e2 : ∀ p, γ (g p) = π (map (algebraMap k K) p) := fun p => congrArg (Ideal.Quotient.mk Q) (Subtype.ext (RingHom.congr_fun e1 p).symm)
  obtain ⟨κ, _, γ, e, e3, hEstimate12⟩ : ∃ (κ : Type) (_ : Field κ) (γ : A →+* κ) (e : K →+* κ), (e.comp (algebraMap k K)).comp constantCoeff = γ.comp g.toRingHom ∧
      ∑ i, e (ψ i) * γ ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = 0 := by
    refine ⟨B ⧸ Q, inferInstance, γ, π.comp C, ringHom_ext (fun r => ?_) fun i => ?_, ?_⟩
    · refine Eq.trans ?_ (e2 _).symm
      rw [map_C, RingHom.comp_apply, constantCoeff_C]; rfl
    · refine Eq.trans ?_ (e2 _).symm
      rw [map_X, πX, RingHom.comp_apply, constantCoeff_X, map_zero]
    · have : ∑ i, algebraMap _ B (C (ψ i) : MvPolynomial (Fin s) K) * u.codRestrict B hB6 ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = 0 := by
        refine Subtype.ext ((map_sum B.val _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h))
        show φ (C (ψ i)) * algebraMap F L (c i) = _
        rw [aeval_C, Algebra.smul_def, mul_comm]
      have := congrArg (Ideal.Quotient.mk Q) this
      rw [map_sum, map_zero] at this
      exact this
  let _i := e.toAlgebra
  let _i := (e.comp (algebraMap k K)).toAlgebra
  have _i : IsScalarTower k K κ := .of_algebraMap_eq fun _ => rfl
  have := coeff_eq_zero_of_linearIndependent hg hψ (fun i => γ ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) (fun i => by
    obtain ⟨p, mp, hp⟩ := hSupp ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨p.map constantCoeff, mp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (congrArg (fun f => p.eval₂ f _) e3).trans ((Polynomial.hom_eval₂ p _ γ _).symm.trans ((congrArg γ hp).trans (map_zero γ)))) hEstimate12 i
  exact one_ne_zero ((map_one γ).symm.trans ((congrArg γ (Subtype.ext h1.symm)).trans this))
end
variable [CharZero k] (hg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) (j : K →ₐ[k] L) {z : σ → K} (hz : IsTranscendenceBasis k z) (algebraic_independent_generators : AlgebraicIndependent F (j ∘ z))
def tensorLift2 (F : Type) [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L] (j : K →ₐ[k] L) : F ⊗[k] K →ₐ[F] L := Algebra.TensorProduct.lift (Algebra.ofId F L) j fun _ _ => Commute.all _ _
omit [CharZero k] in
theorem tensorLift_tmul2 (c : F) (a : K) : tensorLift2 F j (c ⊗ₜ a) = algebraMap F L c * j a := rfl
omit [CharZero k] in
theorem tensorLift_apply_basis (b : Module.Basis ι k K) (x : F ⊗[k] K) : tensorLift2 F j x = Finsupp.linearCombination F (j ∘ b) ((Algebra.TensorProduct.basis F b).repr x) :=
  LinearMap.congr_fun ((Algebra.TensorProduct.basis F b).ext (f₁ := (tensorLift2 F j).toLinearMap) (f₂ := Finsupp.linearCombination F (j ∘ b) ∘ₗ (Algebra.TensorProduct.basis F b).repr.toLinearMap) fun i => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
    rw [Algebra.TensorProduct.basis_apply, tensorLift_tmul2, map_one, one_mul]; rfl) x
omit [CharZero k] in
theorem exists_eq_tensorLift_div (h : IntermediateField.adjoin F (range j) = ⊤) (x : L) : ∃ p q, x = tensorLift2 F j p / tensorLift2 F j q := by
  have le : Algebra.adjoin F (range j) ≤ (tensorLift2 F j).range := Algebra.adjoin_le (range_subset_iff.2 fun a => ⟨1 ⊗ₜ a, (tensorLift_tmul2 j 1 a).trans (by rw [map_one, one_mul])⟩)
  obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (show x ∈ IntermediateField.adjoin F (range j) from h ▸ trivial)
  obtain ⟨p, rfl⟩ := le hr
  obtain ⟨q, rfl⟩ := le hs
  exact ⟨p, q, e⟩
include hg hz algebraic_independent_generators
theorem linearIndependent_extend_scalars {ψ : ι → K} (hψ : LinearIndependent k ψ) : LinearIndependent F (j ∘ ψ) := by
  let _i := j.toRingHom.toAlgebra
  have _i : IsScalarTower k K L := .of_algebraMap_eq fun c => (j.commutes c).symm
  refine linearIndependent_iff'.2 fun s g h i hi => by_contra fun n => spec hz algebraic_independent_generators hg (hψ.comp _ (Subtype.val_injective (p := (· ∈ s)))) (fun x : s => (g i)⁻¹ * g x) ?_ ⟨i, hi⟩ (inv_mul_cancel₀ n)
  simp only [mul_smul]
  rw [← Finset.smul_sum]
  exact (congrArg _ ((Finset.sum_coe_sort s fun x => g x • j (ψ x)).trans h)).trans (smul_zero _)
theorem tensorLift_injective2 : Function.Injective (tensorLift2 F j) := (injective_iff_map_eq_zero _).2 fun x hx =>
  (LinearEquiv.map_eq_zero_iff _).1 (linearIndependent_iff.1 (linearIndependent_extend_scalars hg j hz algebraic_independent_generators (Module.Basis.ofVectorSpace k K).linearIndependent) _ ((tensorLift_apply_basis j _ x).symm.trans hx))
theorem interp (h : IntermediateField.adjoin F (range j) = ⊤) (x : L) (hx : IsAlgebraic F x) : x ∈ (⊥ : IntermediateField F L) := by
  obtain ⟨p, q, e⟩ := exists_eq_tensorLift_div j h x
  by_cases q0 : tensorLift2 F j q = 0
  · rw [e, q0, div_zero]; exact zero_mem _
  let E := IntermediateField.adjoin F {x}
  have _i : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have _j : IsScalarTower k E L := .of_algebraMap_eq fun _ => rfl
  have li := linearIndependent_extend_scalars hg j hz (algebraic_independent_generators.extendScalars E) (Module.Basis.ofVectorSpace k K).linearIndependent
  rw [eq_div_iff q0] at e
  rw [tensorLift_apply_basis j (Module.Basis.ofVectorSpace k K)] at q0
  rw [tensorLift_apply_basis j (Module.Basis.ofVectorSpace k K), tensorLift_apply_basis j (Module.Basis.ofVectorSpace k K)] at e
  generalize (Algebra.TensorProduct.basis F (Module.Basis.ofVectorSpace k K)).repr q = q' at q0 e
  generalize (Algebra.TensorProduct.basis F (Module.Basis.ofVectorSpace k K)).repr p = p' at e
  generalize j ∘ Module.Basis.ofVectorSpace k K = v at q0 e li
  have realSquareMatrix : ∀ l, Finsupp.linearCombination E v (Finsupp.mapRange (algebraMap F E) (map_zero _) l) = Finsupp.linearCombination F v l := fun l => by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i (a : E) => a • v i) fun _ => zero_smul _ _]
    simp only [algebraMap_smul]
  have w := li (a₁ := IntermediateField.AdjoinSimple.gen F x • Finsupp.mapRange (algebraMap F E) (map_zero _) q') (a₂ := Finsupp.mapRange (algebraMap F E) (map_zero _) p') (by
    rw [map_smul, realSquareMatrix, realSquareMatrix]; exact e)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show q' ≠ 0 from fun h => q0 (by rw [h, map_zero]))
  have : x * algebraMap F L (q' i) = algebraMap F L (p' i) := congrArg Subtype.val (DFunLike.congr_fun w i)
  exact IntermediateField.mem_bot.2 ⟨p' i / q' i, by rw [map_div₀, ← this, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]⟩
theorem exists_algHom_extension (h : IntermediateField.adjoin F (range j) = ⊤) {F' L' : Type} [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F')
    (hIndep75 : AlgebraicIndependent F' (j' ∘ z)) : ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c) := by
  let _i : Algebra F L' := ((algebraMap F' L').comp s.toRingHom).toAlgebra
  have _i : IsScalarTower k F L' := .of_algebraMap_eq fun c => (IsScalarTower.algebraMap_apply k F' L' c).trans (congrArg (algebraMap F' L') (s.commutes c).symm)
  obtain ⟨α, hα⟩ := rescaleUnit (tensorLift2 F j).toRingHom (tensorLift2 F j').toRingHom (tensorLift_injective2 hg j hz algebraic_independent_generators)
    (tensorLift_injective2 hg j' hz (AlgebraicIndependent.of_ringHom_of_comp_eq s.toRingHom (RingHom.id L') hIndep75 s.toRingHom.injective rfl)) (exists_eq_tensorLift_div j h)
  have a0 : ∀ c a, α (algebraMap F L c * j a) = algebraMap F' L' (s c) * j' a := fun c a => hα (c ⊗ₜ a)
  have a1 : ∀ a, α (j a) = j' a := fun a => by simpa using a0 1 a
  exact ⟨⟨α, fun c => (congrArg α (j.commutes c).symm).trans ((a1 _).trans (j'.commutes c))⟩, a1, fun c => by simpa using a0 c 1⟩
end FieldTowers
theorem exists_base_change_field {k K σ : Type} [Field k] [Field K] [Algebra k K] {z : σ → K} (hz : IsTranscendenceBasis k z) (F : Type) [Field F] [Algebra k F] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L), IntermediateField.adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K := by
  obtain ⟨M, _, _, _, y, hy⟩ : ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (_ : IsAlgClosed M) (y : σ → M), AlgebraicIndependent F y :=
    ⟨AlgebraicClosure (FractionRing (MvPolynomial σ F)), inferInstance, inferInstance, inferInstance, _, (MvPolynomial.algebraicIndependent_X σ F).map'
      (f := (IsScalarTower.toAlgHom F (FractionRing (MvPolynomial σ F)) _).comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) _))
      ((algebraMap (FractionRing (MvPolynomial σ F)) _).injective.comp (IsFractionRing.injective (MvPolynomial σ F) _))⟩
  let _i : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have _i : IsScalarTower k F M := .of_algebraMap_eq fun _ => rfl
  have hy' : AlgebraicIndependent k y := hy.restrictScalars (algebraMap k F).injective
  have _i := hz.isAlgebraic_field
  obtain ⟨j₀, hj⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := k) (L := IntermediateField.adjoin k (range z)) (M := M) (E := K)
    ((IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.1 hy')).comp hz.1.aevalEquivField.symm.toAlgHom)
  have matrix_point_norm_two_sided : ∀ i, j₀ (z i) = y i := fun i => by
    have := DFunLike.congr_fun hj (hz.1.aevalEquivField (algebraMap _ _ (MvPolynomial.X i : MvPolynomial σ k)))
    refine Eq.trans (congrArg j₀ ?_) (this.trans ((congrArg (IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.1 hy')) (hz.1.aevalEquivField.symm_apply_apply _)).trans
      ((IsFractionRing.lift_algebraMap (g := (MvPolynomial.aeval y : MvPolynomial σ k →ₐ[k] M).toRingHom) (algebraicIndependent_iff_injective_aeval.1 hy') _).trans (MvPolynomial.aeval_X _ _))))
    exact ((hz.1.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)).symm
  let L := IntermediateField.adjoin F (range j₀)
  let j : K →ₐ[k] L := ⟨j₀.toRingHom.codRestrict L fun a => IntermediateField.subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j₀.commutes c)⟩
  have top : IntermediateField.adjoin F (range j) = ⊤ := IntermediateField.lift_injective L (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]; rfl)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, j, top, ?_⟩
  have algebraic_independent_generators : AlgebraicIndependent F (j ∘ z) := .of_comp L.val (by rwa [show L.val ∘ j ∘ z = y from funext matrix_point_norm_two_sided])
  exact (algebraic_independent_generators.isTranscendenceBasis_iff_isAlgebraic.2 (curve_valuation_ratio_cases j hz top)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg
end UniformBounds2.FieldTensorLift
