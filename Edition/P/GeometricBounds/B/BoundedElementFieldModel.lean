/- Reading edition
Constructs a finitely generated characteristic zero field with a transcendence basis whose
finitely many bounded-size elements generate it and lift along every field homomorphism.
-/

import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone.BoundedFieldModel
open MvPolynomial Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

private theorem map_aeval_eq_aeval_comp9 {σ A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (y : σ → A) (H : MvPolynomial σ ℤ) : f (aeval y H) = aeval (f ∘ y) H := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def specializedPoly2 {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) :
    Polynomial R :=
  aeval (fun o : Option (Fin n) => o.elim Polynomial.X fun l => Polynomial.C (u l)) H

private theorem eval_specializedPoly {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) : (specializedPoly2 H u).eval y = aeval (fun o : Option (Fin n) => o.elim y u) H := by
  rw [specializedPoly2, ← Polynomial.coe_evalRingHom, map_aeval_eq_aeval_comp9]
  congr 2
  funext o
  cases o <;> simp

private theorem map_specializedPoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (f : R →+* S) : (specializedPoly2 H u).map f = specializedPoly2 H (f ∘ u) := by
  rw [specializedPoly2, ← Polynomial.coe_mapRingHom, map_aeval_eq_aeval_comp9]
  congr 2
  funext o
  cases o <;> simp

private theorem specializedPoly_eq_map {n : ℕ} {R : Type*} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) : specializedPoly2 H u = (optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom := by
  rw [optionEquivLeft_apply, ← Polynomial.coe_mapRingHom, map_aeval_eq_aeval_comp9]
  unfold specializedPoly2
  congr 2
  funext o
  cases o <;> simp

private theorem specializedPoly_ne_zero {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (H : MvPolynomial (Option (Fin n)) ℤ) (u : Fin n → R) (hu : AlgebraicIndependent ℚ u) (hH : H ≠ 0) :
    specializedPoly2 H u ≠ 0 := by
  intro h0
  apply hH
  apply (optionEquivLeft ℤ (Fin n)).injective
  rw [map_zero]
  ext k : 1
  have hk := congrArg (fun p : Polynomial R => p.coeff k) ((specializedPoly_eq_map H u).symm.trans h0)
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
  rw [Polynomial.coeff_zero]
  have h1 : aeval u (MvPolynomial.map (algebraMap ℤ ℚ) ((optionEquivLeft ℤ (Fin n) H).coeff k)) =
      aeval u (0 : MvPolynomial (Fin n) ℚ) := by
    rw [aeval_map_algebraMap, hk, map_zero]
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hu h1, map_zero])

private theorem alg_of_size_map_iff_of_injective2 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) (y : ι → A) (x : A) (g : ℕ) : AlgOfSize2 g (f ∘ y) (f x) ↔ AlgOfSize2 g y x := by
  have he : (fun o : Option ι => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option ι => o.elim x y := by
    funext o; cases o <;> rfl
  unfold AlgOfSize2 Exceptional2
  simp only [he, ← map_aeval_eq_aeval_comp9, map_eq_zero_iff f hf]

private theorem alg_of_size_coord_of_one_le {ι K : Type} [CommRing K] [Nontrivial K] (y : ι → K) (l : ι) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize2 g y (y l) := by
  classical
  refine ⟨X none - X (some l), ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option ι) ℤ => p.coeff (Finsupp.single none 1)) h
    simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at this
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le) |>.trans hg
  · have hsub : (X none - X (some l) : MvPolynomial (Option ι) ℤ).support ⊆
        {Finsupp.single none 1, Finsupp.single (some l) 1} := by
      intro m hm
      have := support_sub (Option ι) (X none : MvPolynomial (Option ι) ℤ) (X (some l)) hm
      simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    calc ∑ a ∈ (X none - X (some l) : MvPolynomial (Option ι) ℤ).support, ((X none - X (some l) :
          MvPolynomial (Option ι) ℤ).coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single none 1, Finsupp.single (some l) 1} : Finset (Option ι →₀ ℕ)),
          ((X none - X (some l) : MvPolynomial (Option ι) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = 2 := by
          rw [Finset.sum_pair (by simp [Finsupp.single_eq_single_iff])]
          simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
      _ ≤ 2 ^ g := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

private theorem adjoin_preimage_val_eq_top2 {F E : Type*} [Field F] [Field E] [Algebra F E] (S : Set E) :
    IntermediateField.adjoin F (Subtype.val ⁻¹' S : Set (IntermediateField.adjoin F S)) = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.adjoin F S).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, IntermediateField.subset_adjoin F S hx⟩, hx, rfl⟩

theorem exists_bounded_generating_field (G : ℕ → ℕ) (hC : BoundedAlgebraicElementCount G) (s n : ℕ) (hns : n ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (τ : Fin n → K), IsTranscendenceBasis ℚ τ ∧
      (⊤ : IntermediateField ℚ K).FG ∧ ∃ (r : ℕ) (w : Fin r → K), r ≤ G s ∧ (∀ i, AlgOfSize2 s τ (w i)) ∧
        (∀ a, AlgOfSize2 s τ a → ∃ i, w i = a) ∧ gen w = ⊤ ∧
        ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), AlgOfSize2 s (ρ ∘ τ) x → ∃ a, AlgOfSize2 s τ a ∧ ρ a = x := by
  classical
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) ℚ))
  let genericCoords2 : Fin n → Ω := algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) Ω ∘
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) ∘ X)
  have t1 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := MvPolynomial (Fin n) ℚ)
    (A := FractionRing (MvPolynomial (Fin n) ℚ)) (RingHom.ext_rat _ _)
  have t2 := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := FractionRing (MvPolynomial (Fin n) ℚ)) (A := Ω)
    (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have hTransBasis7 : IsTranscendenceBasis ℚ genericCoords2 :=
    ((IsTranscendenceBasis.mvPolynomial (Fin n) ℚ).algebraMap_comp
      (A := FractionRing (MvPolynomial (Fin n) ℚ))).algebraMap_comp
  let genericField : IndependentParameterField := { K := Ω, τ := Fin n, y := genericCoords2, indep := hTransBasis7.1 }
  have hFinite25 : {f : Ω | AlgOfSize2 s genericCoords2 f}.Finite := (hC genericField s (by simpa [genericField] using hns)).1
  set W : Set Ω := {f : Ω | AlgOfSize2 s genericCoords2 f} with hW
  let ValuedField : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ W
  have hMemW2 : ∀ l, genericCoords2 l ∈ W := fun l => alg_of_size_coord_of_one_le genericCoords2 l (le_trans (Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) l.isLt))) hns)
  let τ : Fin n → ValuedField := fun l => ⟨genericCoords2 l, IntermediateField.subset_adjoin ℚ W (hMemW2 l)⟩
  have hinj : Function.Injective (ValuedField.val : ValuedField →+* Ω) := ValuedField.val.injective
  have hbasis : IsTranscendenceBasis ℚ τ := IsTranscendenceBasis.of_comp ValuedField.val ValuedField.val.injective hTransBasis7
  have hsize : ∀ a : ValuedField, AlgOfSize2 s τ a ↔ (a : Ω) ∈ W := fun a =>
    (alg_of_size_map_iff_of_injective2 (ValuedField.val : ValuedField →+* Ω) hinj τ a s).symm
  have hfg : (⊤ : IntermediateField ℚ ValuedField).FG := IntermediateField.fg_def.2
    ⟨Subtype.val ⁻¹' W, hFinite25.preimage Subtype.val_injective.injOn, adjoin_preimage_val_eq_top2 W⟩
  let legendreConnectionMatrix : IndependentParameterField := { K := ValuedField, τ := Fin n, y := τ, indep := hbasis.1 }
  obtain ⟨hEvalBound4, hSizeSpec6⟩ := hC legendreConnectionMatrix s (by simpa [legendreConnectionMatrix] using hns)
  set EffectiveAlgebra : Set ValuedField := {f : ValuedField | AlgOfSize2 s τ f} with hSizeSetDef
  have hSizeSetEq : EffectiveAlgebra = Subtype.val ⁻¹' W := by ext a; exact hsize a
  let T := hEvalBound4.toFinset
  refine ⟨ValuedField, inferInstance, inferInstance, τ, hbasis, hfg, T.card, fun i => (T.equivFin.symm i : ValuedField), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hEvalBound4]; exact hSizeSpec6
  · intro i
    exact (hEvalBound4.mem_toFinset).1 (T.equivFin.symm i).2
  · intro a ha
    exact ⟨T.equivFin ⟨a, hEvalBound4.mem_toFinset.2 ha⟩, by simp⟩
  · have hrange : Set.range (fun i => (T.equivFin.symm i : ValuedField)) = Subtype.val ⁻¹' W := by
      rw [← hSizeSetEq]
      ext a
      constructor
      · rintro ⟨i, rfl⟩; exact (hEvalBound4.mem_toFinset).1 (T.equivFin.symm i).2
      · intro ha; exact ⟨T.equivFin ⟨a, hEvalBound4.mem_toFinset.2 ha⟩, by simp⟩
    show IntermediateField.adjoin ℚ _ = ⊤
    rw [hrange]
    exact adjoin_preimage_val_eq_top2 W
  · intro L _ ρ x hx
    obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
    have hp0 : specializedPoly2 H τ ≠ 0 := specializedPoly_ne_zero H τ hbasis.1 hHNonneg
    have hRootsInRange : ∀ y ∈ ((specializedPoly2 H τ).map (ValuedField.val : ValuedField →+* Ω)).roots,
        y ∈ (ValuedField.val : ValuedField →+* Ω).range := by
      intro y hy
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp0), Polynomial.IsRoot, map_specializedPoly, eval_specializedPoly] at hy
      exact ⟨⟨y, IntermediateField.subset_adjoin ℚ W ⟨H, hHNonneg, hErrorBound, hy⟩⟩, rfl⟩
    have hcard : Multiset.card (specializedPoly2 H τ).roots = (specializedPoly2 H τ).natDegree := by
      have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := (ValuedField.val : ValuedField →+* Ω)) hinj (specializedPoly2 H τ)
      rw [Multiset.filter_eq_self.2 hRootsInRange] at h1
      rw [← Multiset.card_map (ValuedField.val : ValuedField →+* Ω), ← h1,
        IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ hinj]
    have hRhoPos : (specializedPoly2 H τ).map ρ ≠ 0 := Polynomial.map_ne_zero hp0
    have heq : (specializedPoly2 H τ).roots.map ρ = ((specializedPoly2 H τ).map ρ).roots :=
      Multiset.eq_of_le_of_card_le (Polynomial.map_roots_le hRhoPos) (by
        rw [Multiset.card_map, hcard]
        exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
    have hxr : x ∈ ((specializedPoly2 H τ).map ρ).roots := by
      rw [Polynomial.mem_roots hRhoPos, Polynomial.IsRoot, map_specializedPoly, eval_specializedPoly]
      exact hHx
    rw [← heq, Multiset.mem_map] at hxr
    obtain ⟨a, ha, rfl⟩ := hxr
    refine ⟨a, ⟨H, hHNonneg, hErrorBound, ?_⟩, rfl⟩
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, eval_specializedPoly] at ha
    exact ha

end ArithmeticCore.MilnorWood2.Cone.BoundedFieldModel
