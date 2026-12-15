/- Reading edition
Shows powers of y span the function field over k(x), and that plane models and independent
families admit separating good reductions over valuation subrings or almost all places.
-/

module
public import P.Arithmetic.F.FrobeniusReductionGenusPreservation
public import P.Arithmetic.B.BivariateGeneratorsAndPointReduction
public import P.Arithmetic.I.IrreducibilityUnderSpecialization
public import P.Arithmetic.P.PlaneModelIrreducibility
public import P.Arithmetic.I.IrreducibleCurvesHavePlaneModels
public import P.Arithmetic.P.PlaneModelWithPrescribedCoordinate
public import P.Arithmetic.V.ValuationSubringsOverNumberFieldPlaces
public import P.Arithmetic.R.ReducedDerivationsAndSeparatingParameters

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [hasGraphSizeBound k L] [CharZero k]

omit [IsAlgClosed k] [hasGraphSizeBound k L] [CharZero k] in
private theorem IsPlaneModel.span_powers_eq_top {x y : L} {G : k[X][Y]} (h : IsPlaneModel x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem IsPlaneModel.exists_reduction_of_valuation {x y : L} {G : k[X][Y]} (h : IsPlaneModel x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (residueField6 boundedField : Type) (_ : Field residueField6) (_ : Field boundedField) (_ : Algebra residueField6 boundedField) (_ : IsAlgClosed residueField6) (_ : hasGraphSizeBound residueField6 boundedField)
        (R : FrobeniusPointReduction k L residueField6 boundedField), R.baseValuationSubring = V ∧
        (R.IsFrame2 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.IsSeparatingReduction x ∧
        adjoin residueField6 {R.residueMap8 x, R.residueMap8 y} = ⊤ ∧ genus2 k L = genus2 residueField6 boundedField := by
  classical
  have hnNonneg : 0 < G.natDegree := h.nat_degree_pos
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 hnNonneg.ne'
  have hxs : IsSeparatingElement k x :=
    separating_of_finrank_ne_zero h.transcendental h.heightBound22 (by rw [← h.natDegree_eq]; exact hnk)
  have hSpanTop18 := h.span_powers_eq_top
  obtain ⟨T₁, hT₁⟩ := exists_finite_irreducibility_data h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := FrobeniusPointReduction.genus_eq_of_good_reduction hxs hSpanTop18
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let residueField6 := IsLocalRing.ResidueField V
  have hAlgClosed4 : IsAlgClosed residueField6 := is_alg_closed_residue_field2 V
  let r : V →+* residueField6 := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', hGPrimeBound, hGPrimeMonic⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' residueField6 r
  obtain ⟨boundedField, _, _, _, ξ, υ, hb⟩ := exists_plane_model_of_irreducible (hGPrimeMonic.map (mapRingHom r)) hirr
  have h' : IsPlaneModel x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, hResidueEq, -, hyAux8, hxr, hyr, projHeight_factorial⟩ :=
    exists_frobenius_point_reduction V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin residueField6 {R.residueMap8 x, R.residueMap8 y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.heightBound22
  have hfr := projHeight_factorial.power_frame_of_adjoin_eq_top hyAux8 hgen
  have hnb : (G.natDegree : residueField6) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : residueField6) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hsb : IsSeparatingElement residueField6 (R.residueMap8 x) := by
    rw [hxr]
    refine separating_of_finrank_ne_zero hb.transcendental hb.heightBound22 ?_
    rw [← hb.natDegree_eq, hGPrimeMonic.natDegree_map, hGPrimeBound]
    exact hnb
  have hprim := projHeight_factorial.isSeparatingReduction_of_good hxs hsb
  have hGenusEq : genus2 k L = genus2 residueField6 boundedField :=
    hT₂ residueField6 boundedField R hfr (fun a ha => by rw [hResidueEq]; exact hV a (by simp [ha])) hprim
  exact ⟨residueField6, boundedField, inferInstance, inferInstance, inferInstance, hAlgClosed4, inferInstance, R, hResidueEq, hfr, hprim, hgen,
    hGenusEq⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [hasGraphSizeBound k L] [IsGalois F k]

variable (k L) in
theorem exists_good_reduction_almost_all {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (residueField6 boundedField : Type) (_ : Field residueField6) (_ : Field boundedField) (_ : Algebra residueField6 boundedField) (_ : IsAlgClosed residueField6) (_ : hasGraphSizeBound residueField6 boundedField)
        (R : FrobeniusPointReduction k L residueField6 boundedField), R.LiesOverFinitePlace l ∧ R.IsGoodReductionOver K ∧ R.IsSeparatingReduction (algebraMap K L x) ∧
        ∀ i, R.HasIndependentReductions fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := exists_plane_model_with_first_coord k L hx
  obtain ⟨T, hT⟩ := hG.exists_reduction_of_valuation
  have hSpanTop18 := hG.span_powers_eq_top
  choose denoms2 hTPow using fun i =>
    FrobeniusPointReduction.exists_finite_coeffs_for_independence hSpanTop18 (linear_independent_base_change k L (hu i))
  obtain ⟨S, hS⟩ := exists_places_finset_integral F (T ∪ Finset.univ.biUnion denoms2)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := exists_valuationSubring_over_place k l
  have hmem := hS l hl V hV
  obtain ⟨residueField6, boundedField, _, _, _, hAlgClosed4, _, R, hResidueEq, hfr, hprim, hgen, hGenusEq⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨residueField6, boundedField, inferInstance, inferInstance, inferInstance, hAlgClosed4, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.regular4⟩, hGenusEq, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← hResidueEq]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine hTPow i residueField6 boundedField R hfr fun a ha => ?_
    rw [hResidueEq]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end ArithmeticCore.FrobeniusProjectiveFiltration
