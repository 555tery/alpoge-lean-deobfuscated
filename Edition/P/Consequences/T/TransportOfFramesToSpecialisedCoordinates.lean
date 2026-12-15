/- Reading edition
Uses field embeddings and specialisation bounds to transfer a frame’s logarithmic
derivative criterion while retaining algebraic independence and coordinate size bounds.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.E.ExtendingSpecialisationsToFieldEmbeddings
public import P.Consequences.T.TransportOfLogDerivativeVanishing
import P.Consequences.B.BoundedChartArithmetic
import P.Consequences.A.AlgebraicSizeBaseChangeAndUniqueness

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem map_aeval_option_int {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem is_algebraic_adjoin_union_of_alg_of_size {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, AlgOfSize2 g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (DifferenceEquationsReduction.is_algebraic_adjoin_of_alg_of_size2 hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem exists_point_over_intermediate_field (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.InChart2 o ξ) (hXiMem8 : ∀ l, ξ l ∈ K) : ∃ P : S.G.RationalPoint2 K, P.Has2 fun l => ⟨ξ l, hXiMem8 l⟩ := by
  refine importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, hXiMem8 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem exists_transferred_frame_of_spec {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hRpowLe : SpecialisationSizeBound G) (S : ProductCompatibility) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.SpecialisationSubgroupData g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (modularRelationBound : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i)) (hspec : SpecializesPolynomialRelations S.E W modularRelationBound)
    (hActionAux : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval modularRelationBound h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (coordIndex3 : Fin (S.r + 1) → ι) (targetPoint2 : S.G.RationalPoint2 Ω₁)
    (hPBoundBase : targetPoint2.Has2 fun l => W (coordIndex3 l)) (hInChart2 : S.ω.InChart2 o fun l => W (coordIndex3 l)) (x : S.G.RationalPoint2 S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.Has2 w) (hBAux2 : ∀ l, modularRelationBound (coordIndex3 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : ImportedGeneralCase e ξ T w) :
    ∃ (baseMap : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.RationalPoint2 Ω₁), Q₀.Has2 baseMap ∧ S.ω.InChart2 o baseMap ∧ S.specialisations (targetPoint2 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.logDerivative D targetPoint2 a = 0) → ∀ l, D (baseMap l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.logDerivative D targetPoint2 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (coordIndex3 t)) ∧ ∀ l, AlgOfSize2 g (fun t : T => W (coordIndex3 t)) (baseMap l) := by
  classical
  obtain ⟨hPderivDegree, hHas, hSizeInput, hXiSize⟩ := Ψ.sized
  have hGAux2 : G m ≤ G^[50] m := by
    have h := hG.iterate_growth_le_tower (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hImportedGeneralCase : ImportedGeneralCase (G m) W T' modularRelationBound := general_case_of_bounded_nonvanishing hspec hind fun h hb => hActionAux h (hb.mono hGAux2)
  have hOpenW : W (coordIndex3 o) = 1 := hInChart2.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (coordIndex3 o) - 1) (by simp [hOpenW])
    rw [← hBAux2 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.specialisations P := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hxw hPderivDegree.2.1 hwo).2 hgen.1
  have hPs : P.Specialises2 S.E targetPoint2 :=
    hRpowLe S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' modularRelationBound hcard hind hImportedGeneralCase targetPoint2 x (fun l => X (coordIndex3 l))
      (fun l => W (coordIndex3 l)) (by simpa using hPBoundBase) (by simpa [hBAux2] using hxw) hPBoundBase (fun l => hsize (coordIndex3 l)) hx
  have hXiRelations : SpecializesPolynomialRelations S.E ξ fun l => W (coordIndex3 l) :=
    (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hPBoundBase hPderivDegree.2.1 hOpenW).1 hPs
  have hIndep4 : AlgebraicIndependent ℚ fun t : T => W (coordIndex3 t) := by
    by_contra hCoordinateDependence
    have hAlgIndep11 : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hind
    have hFrameCond : IndependentParameterField.StructuralData { K := Ω₁, τ := T', y := fun t : T' => W t, indep := hAlgIndep11 } m
        (fun t : T => W (coordIndex3 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, hHNeZero7, hHSpec18, hEstimate11⟩ := (hT.1.2.2.1 : Size2.HasTranscendenceBound G) _ m T _ hFrameCond hCoordinateDependence
    refine hgen.2 ⟨H, hHNeZero7, hHSpec18.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => coordIndex3 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact hEstimate11)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, hBAux2] using h1
  have hAlgIndep9 : AlgebraicIndependent S.E fun t : T => W (coordIndex3 t) := (S.algebraic_independent_iff_rat _).2 hIndep4
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have hXiMem8 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have hEtaMem5 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    is_algebraic_adjoin_union_of_alg_of_size hSizeInput Ψ.has_transfer.2.2
  obtain ⟨f, hf⟩ := exists_alg_hom_extending_specialisation ξ (fun l => W (coordIndex3 l)) T
    (fun l => DifferenceEquationsReduction.is_algebraic_adjoin_of_alg_of_size2 hSizeInput (hXiSize l)) hXiRelations hAlgIndep9 K hXiMem8 hK
  obtain ⟨AnalyticCoverData, hPK⟩ := exists_point_over_intermediate_field S K hPderivDegree hXiMem8
  obtain ⟨structureProperties, hQSpec5⟩ := exists_point_over_intermediate_field S K Ψ.has_transfer.1 hEtaMem5
  have hPrime6 : S.G.map S.homogeneous (K.val.restrictScalars S.k) AnalyticCoverData = P :=
    (S.G.map_has_coords S.homogeneous _ hPK).ext hHas
  have hIdealEq2 : S.G.map S.homogeneous (K.val.restrictScalars S.k) structureProperties = Ψ.Q :=
    (S.G.map_has_coords S.homogeneous _ hQSpec5).ext Ψ.has_transfer.2.1
  have hMappedCoords2 : targetPoint2.Has2 fun l => f ⟨ξ l, hXiMem8 l⟩ := by simpa only [hf] using hPBoundBase
  have hMapPoint : S.G.map S.homogeneous (f.restrictScalars S.k) AnalyticCoverData = targetPoint2 :=
    (S.G.map_has_coords S.homogeneous _ hPK).ext hMappedCoords2
  obtain ⟨Q₀, hQ3⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) structureProperties = Q₀ := ⟨_, rfl⟩
  have hQCoords : Q₀.Has2 fun l => f ⟨Ψ.η l, hEtaMem5 l⟩ := hQ3 ▸ S.G.map_has_coords S.homogeneous _ hQSpec5
  refine ⟨fun l => f ⟨Ψ.η l, hEtaMem5 l⟩, Q₀, hQCoords, ⟨Ψ.has_transfer.1.1, ?_, importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hQCoords⟩,
    ?_, fun D hD l => ?_, fun v => ?_, hIndep4, fun l => ?_⟩
  · change f ⟨Ψ.η o, hEtaMem5 o⟩ = 1
    rw [show (⟨Ψ.η o, hEtaMem5 o⟩ : K) = 1 from Subtype.ext Ψ.has_transfer.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (AnalyticCoverData - structureProperties) := by
      rw [map_sub, hPrime6, hIdealEq2]
    have h2 : targetPoint2 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (AnalyticCoverData - structureProperties) := by
      rw [map_sub, hMapPoint, hQ3]
    rw [h2, S.locus_map_eq, ← Ψ.hHyp3, h1, S.locus_map_eq]
  · exact deriv_vanish_of_log_relations_map S K f hHas hPderivDegree hXiMem8 Ψ.lam ⟨Ψ.η l, hEtaMem5 l⟩ (fun D' hD' => Ψ.mapColumn D' hD' l) hMappedCoords2 D hD
  · have e1 := S.exists_derivation_map_iff K.val AnalyticCoverData v
    rw [hPrime6] at e1
    have e2 := S.exists_derivation_map_iff f AnalyticCoverData v
    rw [hMapPoint] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, hHNeZero7, hHSpec18, hEstimate11⟩ := Ψ.has_transfer.2.2 l
    refine ⟨H, hHNeZero7, hHSpec18, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, hEtaMem5 l⟩ : K) fun t => ⟨ξ t, hXiMem8 t⟩) H = 0 :=
      Subtype.val_injective ((map_aeval_option_int K.val.toRingHom _ _ H).trans hEstimate11)
    have h := map_aeval_option_int f.toRingHom (⟨Ψ.η l, hEtaMem5 l⟩ : K) (fun t : T => ⟨ξ t, hXiMem8 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end ArithmeticResults.LogCotangent2.FramePeriodReduction
