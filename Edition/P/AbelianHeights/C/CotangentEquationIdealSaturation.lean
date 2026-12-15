/- Reading edition
Uses a smooth presentation obtained by inverting Δ to show that vanishing on all field
valued solutions with Δ nonzero implies membership in the saturated equation ideal.
-/

module
public import P.AbelianHeights.E.EffectiveSaturationAndIdealMembership
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial
open scoped TensorProduct

namespace JacobianPresentation

variable {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι) (K : Type) [Field K]

private abbrev IndependentPolynomialRing : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev ExtendedPolynomialRing : Type := MvPolynomial (V.dependent ⊕ Unit) (V.IndependentPolynomialRing K)

private def liftVariable (l : ι) : V.ExtendedPolynomialRing K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.ExtendedPolynomialRing K := aeval (V.liftVariable K)

private def extendedRelations : V.dependent ⊕ Unit → V.ExtendedPolynomialRing K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev ExtendedQuotient : Type := V.ExtendedPolynomialRing K ⧸ Ideal.span (Set.range (V.extendedRelations K))

private theorem pderiv_dependent_coord (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.liftVariable K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold liftVariable
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases hANeL : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext hANeL
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => hANeL (by rw [e])
      simp [Ne.symm hANeL, Ne.symm this]
  · have hANeL : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm hANeL]

private theorem pderiv_dependent_lift (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.liftVariable K l from aeval_X _ _, V.pderiv_dependent_coord K a l]

private theorem pderiv_aux_lift_eq_zero (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.liftVariable K l from aeval_X _ _]
    unfold liftVariable
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def extendedPreSubmersivePresentation : Algebra.PreSubmersivePresentation (V.IndependentPolynomialRing K) (V.ExtendedQuotient K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.extendedRelations K) id Function.injective_id

private theorem jacobi_matrix_eq_pderiv (i j : V.dependent ⊕ Unit) :
    (V.extendedPreSubmersivePresentation K).jacobiMatrix i j = pderiv i (V.extendedRelations K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobi_matrix_det_eq_lift_det_mul_delta : (V.extendedPreSubmersivePresentation K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.extendedPreSubmersivePresentation K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobi_matrix_eq_pderiv, extendedRelations, pderiv_aux_lift_eq_zero]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobi_matrix_eq_pderiv, extendedRelations, pderiv_dependent_lift, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobi_matrix_eq_pderiv, extendedRelations, pderiv_aux_lift_eq_zero, pderiv_X]

private theorem isUnit_delta_in_quotient : IsUnit (algebraMap (V.ExtendedPolynomialRing K) (V.ExtendedQuotient K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.ExtendedPolynomialRing K) (V.ExtendedQuotient K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.ExtendedPolynomialRing K) (V.ExtendedQuotient K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def extendedSubmersivePresentation : Algebra.SubmersivePresentation (V.IndependentPolynomialRing K) (V.ExtendedQuotient K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.extendedPreSubmersivePresentation K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.jacobi_matrix_det_eq_lift_det_mul_delta K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.isUnit_delta_in_quotient K), V.isUnit_delta_in_quotient K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.dvd2))

private theorem extended_quotient_isReduced : IsReduced (V.ExtendedQuotient K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.IndependentPolynomialRing K) (V.ExtendedQuotient K) :=
    (V.extendedSubmersivePresentation K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.IndependentPolynomialRing K)
  have : IsReduced (L ⊗[V.IndependentPolynomialRing K] V.ExtendedQuotient K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.IndependentPolynomialRing K) (A := L) (B := V.ExtendedQuotient K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.ExtendedQuotient K) (Algebra.ofId (V.IndependentPolynomialRing K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.IndependentPolynomialRing K) (V.ExtendedQuotient K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.IndependentPolynomialRing K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem exists_delta_pow_mul_mem_of_lift_mem (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.extendedRelations K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let localizationMap2 : V.IndependentPolynomialRing K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.ExtendedPolynomialRing K →+* Localization.Away δ := eval₂Hom localizationMap2
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, localizationMap2, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.liftVariable K l from aeval_X _ _]
      unfold liftVariable
      split_ifs with h <;> simp [χ, localizationMap2]
  have hIJ : Ideal.span (Set.range (V.extendedRelations K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [extendedRelations, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [extendedRelations, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end JacobianPresentation

private theorem exists_field_map_ker_le_prime {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open JacobianPresentation in
theorem mem_saturation_of_vanishing : localizedNullstellensatz := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.extendedRelations K)))
      (V.extendedRelations K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.extendedRelations K))) (V.lift K f) = 0 := by
    have := V.extended_quotient_isReduced K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 hPrime
    have : 𝔭.IsPrime := hPrime
    obtain ⟨S, _, φ, hφ⟩ := exists_field_map_ker_le_prime 𝔭
    let ψ : V.ExtendedPolynomialRing K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.ExtendedPolynomialRing K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.liftVariable K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.liftVariable K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have hAux31 : ∀ j, ψ (V.extendedRelations K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.liftVariable K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact hAux31 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.liftVariable K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := hAux31 (Sum.inr ())
      simp [extendedRelations, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.extendedRelations K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.exists_delta_pow_mul_mem_of_lift_mem K f hmem

end ArithmeticCore.AbelianHeights2
