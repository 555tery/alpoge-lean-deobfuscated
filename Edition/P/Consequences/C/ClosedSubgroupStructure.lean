/- Reading edition
Proves that every Zariski-closed subgroup of algebraic points admits the required
structural subgroup, by obtaining derivation, basis and transcendence data from an
auxiliary construction.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.F.FiniteCoverBySpecializationSets
public import P.Consequences.D.DivisibilityByGenericMultiplication

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial importedLogForms

theorem closed_subgroup_structure : ClosedSubgroupFiniteIndexModel := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, hdSpec, hd⟩ :=
    ClosedSubgroupFiniteIndexModel.exists_maximal_chart_trdeg S (H : Set (S.G.RationalPoint2 S.E)) H.zero_mem
  have hNonzero : (S.specialisations W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.zariskiDominated (S.specialisations W) W :=
        (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.exists_finite_approx_smul (RationalPoint2.has_rep W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := hNonzero
  have hpMemH : p₀ ∈ H := ClosedSubgroupFiniteIndexModel.mem_of_specialisation_of_closed S hH hW hp₀
  set Z := W + S.const L (-p₀) with hZDef
  have hDataZ : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) Z :=
      ClosedSubgroupFiniteIndexModel.zariski_dominated_add_const S H hW (H.neg_mem hpMemH)
  have h0 : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations Z := by
    have h := ProductCompatibility.SpecialisationLemmas.specialises_add_const S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.map_toAlgHom_self S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := RationalPoint2.exists_normalized_rep S.homogeneous Z
  have hDisjAux : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, hZeroEq, hWitness⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (-W)
    have e1 := GenericPointTranslateCover.trdeg_sub_le_of_normalized (E := S.E) S.G S.homogeneous hWitness 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).Has2 v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [hZDef]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact hWitness
    exact hdSpec.trans (e1.trans (GenericPointTranslateCover.trdeg_sub_le_of_normalized (E :=
        S.E) S.G S.homogeneous hy' (-p₀) hv' hZeroEq.2.1))
  have hsub : ∀ z ∈ S.specialisations Z, ∀ w ∈ S.specialisations Z, ∀ c ∈ S.specialisations Z,
      z + w - c ∈ S.specialisations Z := fun z hz w hw c hc =>
    ClosedSubgroupFiniteIndexModel.add_sub_mem_of_maximal_trdeg S H hH hd hDataZ hy' hb' hDisjAux hDataZ hz hw hc
  let H₀ : AddSubgroup (S.G.RationalPoint2 S.E) :=
    { carrier := S.specialisations Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have hHeightEq : S.specialisations Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, hMapEq12⟩ := ProductCompatibility.SpecialisationLemmas.exists_generating_model S Z
  refine ⟨H₀, fun p hp => ClosedSubgroupFiniteIndexModel.mem_of_specialisation_of_closed S hH hDataZ hp, ?_,
    ClosedSubgroupFiniteIndexModel.divisible_of_maximal_trdeg S H hH hd hDataZ hy' hb' hDisjAux H₀ hHeightEq,
        K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := ClosedSubgroupFiniteIndexModel.exists_embedInterval_eq S (H : Set (S.G.RationalPoint2 S.E))
    have hCAux4 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, hEtaEq3⟩ := hC j
      exact ClosedSubgroupFiniteIndexModel.mem_of_specialisation_of_closed S hH hη (hEtaEq3 ▸ hc)
    have hCZ : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, hEtaEq3⟩ := hC j
      rw [hEtaEq3] at hw hc
      have := ClosedSubgroupFiniteIndexModel.add_sub_mem_of_maximal_trdeg S H hH hd hDataZ hy' hb' hDisjAux hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, hCAux4 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have hNonzero : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos hNonzero]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := hCZ j p hj hNonzero.some hNonzero.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← ProductCompatibility.SpecialisationLemmas.locus_map_eq S K₀.val P₀, hMapEq12]; exact hHeightEq

end ArithmeticResults.LogCotangent2
