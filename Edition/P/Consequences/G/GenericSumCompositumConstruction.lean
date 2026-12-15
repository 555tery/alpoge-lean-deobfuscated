/- Reading edition
Shows every point specializes to a base-field point and constructs a linearly disjoint
extension housing a generic point and another point with algebraic dependence data for
their sum coordinates.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LinearDisjointnessIndependence
public import P.Consequences.A.AlgebraicSizeBaseChangeAndUniqueness
public import P.Consequences.A.AlgebraicIndependenceExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial ArithmeticCore.V.Vojta importedLogForms

variable (S : ProductCompatibility) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem specialises_of_witt_subst_family_eq_univ {P : S.G.RationalPoint2 K₀} (hP : S.specialisations P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.RationalPoint2 M) : P.Specialises2 S.E X := by
  rw [← ProductCompatibility.locus_vanishing_iff_specialises, hP]
  intro q e hq hEvalZero
  exact (ProductCompatibility.locus_vanishing_iff_specialises S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => hEvalZero p (Set.mem_univ p)

private theorem exists_alg_hom_apply_ne_zero {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, hIndexJ⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J hIndexJ => h J hIndexJ)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem exists_base_specialization (δ : S.G.RationalPoint2 L) : ∃ e : S.G.RationalPoint2 S.E, δ.Specialises2 S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := RationalPoint2.exists_normalized_rep S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := exists_alg_hom_apply_ne_zero (E := S.E) (A := A) (one_ne_zero (α := A))
  let lower_bound_ack_iterate : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (lower_bound_ack_iterate l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval lower_bound_ack_iterate (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (A.val.restrictScalars S.k) lower_bound_ack_iterate (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (ψ.restrictScalars S.k) lower_bound_ack_iterate (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : lower_bound_ack_iterate o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.RationalPoint2 S.E, e.Has2 fun l => ψ (lower_bound_ack_iterate l) :=
    RationalPoint2.exists_point_of_equations S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, RationalPoint2.specialises_of_common_coordinates A.val Subtype.val_injective ψ lower_bound_ack_iterate hb he⟩

theorem aeval_base_mem_intermediateField {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (hWitness : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hWitness i)

theorem exists_disjoint_sum_extension {g : ℕ} (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.InChart2 chartIndex4 ζ) (hDataZ : Z.Has2 ζ)
    (hZInv : AlgebraicIndependent S.E fun t : T₀ => ζ t) (hSizeBound19 : ∀ l, AlgOfSize2 g (fun t : T₀ => ζ t) (ζ l))
    (hZNondeg : S.specialisations Z = Set.univ) (δ : S.G.RationalPoint2 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.InChart2 o b) (hb : δ.Has2 b)
    (hbIntegrable : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (indexedWittVariables : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 indexedWittVariables ∧
      indexedWittVariables chartIndex4 = 1 ∧ SpecializesPolynomialRelations S.E ζ indexedWittVariables ∧ SpecializesPolynomialRelations S.E indexedWittVariables ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have hProductMapInj : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with hDiffPos
  obtain ⟨e, he⟩ := exists_base_specialization S δ
  have hSpecialises8 : ∀ p : S.G.RationalPoint2 S.E, (Z' + δ').Specialises2 S.E p := fun p => by
    have h1 : Z.Specialises2 S.E (p - e) := by
      have : p - e ∈ S.specialisations Z := by rw [hZNondeg]; trivial
      exact this
    have h2 : (-δ).Specialises2 S.E (-e) := by simpa using ProductCompatibility.specialises_zsmul S he (-1)
    have h3 := importedLogForms.importedGroupLaw.specialises_sub_map S.G S.homogeneous i₀ i₁ hProductMapInj h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.specialisations (Z' + δ') = Set.univ := Set.eq_univ_of_forall hSpecialises8
  have hXBound4 : (Z' + δ').Specialises2 S.E Z := specialises_of_witt_subst_family_eq_univ S hxu K₀ Z
  have hXPowLeZ : Z.Specialises2 S.E (Z' + δ') := specialises_of_witt_subst_family_eq_univ S hZNondeg _ _
  have hx0 : (Z' + δ').1.rep chartIndex4 ≠ 0 :=
    hXBound4.ne_zero_of_ne_zero (RationalPoint2.has_rep _) hDataZ (by rw [hZc.2.1]; exact one_ne_zero)
  set indexedWittVariables := ((Z' + δ').1.rep chartIndex4)⁻¹ • (Z' + δ').1.rep with hRepDef
  have hxh : (Z' + δ').Has2 indexedWittVariables := (RationalPoint2.has_rep _).smul (inv_ne_zero hx0)
  have hxo : indexedWittVariables chartIndex4 = 1 := by simp [indexedWittVariables, hx0]
  have hSpecializes5 : SpecializesPolynomialRelations S.E ζ indexedWittVariables := (RationalPoint2.specialises_iff_normalized_aeval hDataZ hxh hZc.2.1 hxo).1 hXPowLeZ
  have hZetaSpec9 : SpecializesPolynomialRelations S.E indexedWittVariables ζ := (RationalPoint2.specialises_iff_normalized_aeval hxh hDataZ hxo hZc.2.1).1 hXBound4
  have hyi := UsesStepsOfStabilizerClosure.algIndep_sum_of_productMap_inj i₀ i₁ hProductMapInj hZInv hbIntegrable
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => indexedWittVariables s := by
    rw [algebraicIndependent_iff] at hZInv ⊢
    intro q hq
    apply hZInv q
    have h := hZetaSpec9 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, AlgOfSize2 g (fun s : T₀ => indexedWittVariables s) (indexedWittVariables l) := fun l => by
    obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hSizeBound19 l
    refine ⟨H, hHNonneg, hErrorBound, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := hSpecializes5 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact hEstimate11)
    rw [aeval_map_algebraMap, aeval_rename, ← e indexedWittVariables] at h1
    exact h1
  have hZetaBound4 : ∀ l, AlgOfSize2 g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hSizeBound19 l
    refine ⟨H, hHNonneg, hErrorBound, ?_⟩
    have h := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [hEstimate11, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have hZetaIndependent : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => indexedWittVariables s) ∪ ζ' '' ↑T₀
  have hPreserved2 : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (indexedWittVariables l) := fun l =>
    isAlgebraic_adjoin_trans B _ (by rintro a ⟨s, rfl⟩; exact hPreserved2 _ (Or.inl ⟨s, rfl⟩))
      (is_algebraic_adjoin_of_alg_of_size2 hxi (hxs l))
  have hZetaAux7 : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    isAlgebraic_adjoin_trans B _ (by rintro a ⟨s, rfl⟩; exact hPreserved2 _ (Or.inr ⟨s, s.2, rfl⟩))
      (is_algebraic_adjoin_of_alg_of_size2 hZetaIndependent (hZetaBound4 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range indexedWittVariables ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have hZCoords : Z'.Has2 ζ' := S.G.map_has_coords S.homogeneous _ hDataZ
    have hDeltaCoords : δ'.Has2 b₁ := S.G.map_has_coords S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh hZCoords
    have hw : (Z' + δ' - Z').Has2 fun m => aeval (Sum.elim indexedWittVariables ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh hZCoords j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have hStruct : ∀ m, aeval (Sum.elim indexedWittVariables ζ') (S.G.law j m) ∈ F := fun m =>
      aeval_base_mem_intermediateField S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.exists_finite_approx_smul hDeltaCoords
    have hu' : u = (aeval (Sum.elim indexedWittVariables ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim indexedWittVariables ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (hStruct o)) (hStruct l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    isAlgebraic_adjoin_trans B (Set.range indexedWittVariables ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, hZetaAux7 m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, htSpec5, hNormLe, hva, hcard⟩ := exists_strict_preserving_rel (fun s : T₀ => indexedWittVariables s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [hPreserved2 _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, indexedWittVariables,
    t, hxh, hxo, hSpecializes5, hZetaSpec9, htSpec5, ?_, hNormLe, fun l => ⟨hva _ (hZetaAux7 l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
