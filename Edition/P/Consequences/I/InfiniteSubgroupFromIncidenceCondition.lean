/- Reading edition
Uses the incidence condition and spanning logarithmic forms to obtain an infinite subgroup
whose translates of the given point satisfy all prescribed homogeneous equations.
-/

module
public import P.Consequences.L.LiftedFormsPreserveProperties
public import P.Consequences.L.LiftedValueFormulas
public import P.Consequences.C.CoefficientAbsorbingEquations
public import P.Consequences.R.RestrictLogFormsToAdditionalEquations
public import P.Consequences.L.LogFormValuesAtFullDifferentialRank
public import P.Consequences.I.InfiniteZeroLocusFromDifferentials
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial Module SpecialisationClosureToGroupBound
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem exists_infinite_subgroup_of_incidence [CharZero k] (hCoset : SpecialisationsClosedUnderSubAdd) (hρ : Homogeneous2 ρ)
    {ω : importedLogForms ρ} (G : ω.importedGroupLaw) (hω : ω.Spanning2) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : Homogeneous2 σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.RationalPoint2 E} (hP : P.Has2 fun l => algebraMap F E (z l))
    (hs : (restrict2 (liftedForms (NonunitCoeffIndex σ) ω) (liftedEquation k σ)).HasFullRankDifferentialModel fun j => algebraMap F E (extendedCoordinates2 z (indexedCoeff σ) j)) :
    ∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ := by
  classical
  obtain ⟨o', K, _, _, ξ, hLambdaBound, hzoNe, hMemRange8, hadj, hSigmaSpec6, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = leadingCoefficientSpace (NonunitCoeffIndex σ) r p := ⟨_, ((leadingCoefficientSpace (NonunitCoeffIndex σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, hLambdaEmpty⟩ := liftedLambda_eq_empty (S := NonunitCoeffIndex σ) hLambdaBound
  simp only [Equiv.symm_apply_apply] at hnone hLambdaEmpty
  subst hnone
  have hXi11 : ∀ i, aeval ξ (eqns (S := NonunitCoeffIndex σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using hSigmaSpec6 (Sum.inl i)
  have hAevalZero14 : ∀ i, aeval ξ (liftedEquation k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using hSigmaSpec6 (Sum.inr (o, i))
  set ω' := restrict2 (liftedForms (NonunitCoeffIndex σ) ω) (liftedEquation k σ) with hOmega
  have hBounds2 : ω'.InChart2 (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, none)) ξ :=
    ⟨hLambdaBound, hMemRange8, fun i => by simpa [aeval_map_algebraMap] using hSigmaSpec6 i⟩
  obtain ⟨m, e, he⟩ := log_form_values_of_full_rank (spanning_restrict _ (spanning_liftedForms hω)) hBounds2 hadj hpos hrank
  have hAction4 : ∀ s : NonunitCoeffIndex σ, ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := unit_coordinate_relations hXi11 o s
    simp only [hMemRange8, one_pow] at h0 h1 h2
    set cs := ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.value2 (coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inr (s, 0))) (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, none)) ξ D =
        ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 1))) * D cs := fun D => liftedValue_inr ω s 0 o hMemRange8 (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.value2 (coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inr (s, 1))) (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, none)) ξ D =
        -(ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 3))) * cs) * (ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (liftedValue_inr ω s 1 o hMemRange8 (D.restrictScalars k)).trans ?_
      have hu : ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [valueOrComplementIndex, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inr (s, 0))
    set one_le_I_two := coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inr (s, 1))
    set endpointPermutation := ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 3)))
    set lam := -(endpointPermutation * cs) with hLamLowerBound
    have hds : ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : endpointPermutation ≠ 0 := fun h => by simp [endpointPermutation, h] at h2
    have hDivBound : ∀ j, algebraMap E K (e j one_le_I_two) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have hAtZero := congrFun hD i0
      have hFirst := congrFun hD one_le_I_two
      simp only at hAtZero hFirst
      rw [← hAtZero, ← hFirst, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j one_le_I_two) / algebraMap E K (e j i0) := by
          rw [hDivBound j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have hLamBound2 : lam - 1 = -endpointPermutation := by linear_combination (-endpointPermutation) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [hLamBound2, hLamLowerBound, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.value2 i0 (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := FieldDerivations.isAlgebraic_of_derivations_zero hD0
      have hdeg := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs hdeg))
  have hMemFieldRange : ∀ κ : ExtendedCoeffIndex (NonunitCoeffIndex σ), ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [hMemRange8]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := unit_coordinate_relations hXi11 o s
      simp only [hMemRange8, one_pow] at h0 h1 h2
      have hc := hAction4 s
      have hds : ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 1))) = (ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 2))) = 1 - ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 3))) = (ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set leadCoeffs : Fin (r + 1) → K := fun l => ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (l, none)) with hLeadDef
  have hAdjoinTop4 : IntermediateField.adjoin E (Set.range leadCoeffs) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = leadingCoefficientSpace (NonunitCoeffIndex σ) r p := ⟨_, ((leadingCoefficientSpace (NonunitCoeffIndex σ) r).apply_symm_apply j).symm⟩
    rw [coord_eq_mul_base hXi11 hMemRange8 l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hMemFieldRange κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have hCoordEq15 : ω.InChart2 o leadCoeffs := ⟨hLambdaEmpty, hMemRange8, fun i => by
    have := hXi11 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, hLeadDef] using this⟩
  have fiberSumTensor : ImageSpannedOverBase (fun (D : Derivation E K K) a => ω.value2 a o leadCoeffs D) fun _ => True := by
    refine ⟨m, fun j a => e j (coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.value2 a (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, none)) ξ D) = fun a => ω.value2 a o leadCoeffs D := by
      intro D
      funext a
      exact liftedValue_inl ω a o hMemRange8 D
    have hSpan : Submodule.span K (Set.range fun j a => algebraMap E K (e j (coeffIndexEquiv (NonunitCoeffIndex σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hSpan]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, hXiSpec⟩ : ∃ Ξ : G.RationalPoint2 K, Ξ.Has2 leadCoeffs :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hCoordEq15.2.2 ⟨o, hLambdaEmpty, by rw [hCoordEq15.2.1]; exact one_ne_zero⟩
  have hsub := hCoset k r ι ρ hρ ω G hω E K o leadCoeffs Ξ hCoordEq15 hXiSpec hAdjoinTop4 fiberSumTensor
  have hzEq : algebraMap F E (z o) ≠ 0 := by simpa [extendedCoordinates2, mul_vec_eq_of_cm_fixed_torsion] using hzoNe
  have hP1 : P.Has2 fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero hzEq) using 1
    funext l
    simp [div_eq_inv_mul]
  have hSpecializes3 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval leadCoeffs q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => leadingCoefficientSpace (NonunitCoeffIndex σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, extendedCoordinates2, mul_vec_eq_of_cm_fixed_torsion, Function.comp_def] using this
  have hSpecialises6 : Ξ.Specialises2 E P :=
    (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hXiSpec hP1 hCoordEq15.2.1 (div_self hzEq)).2 hSpecializes3
  have hsFamily : ∀ s, ξ (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0))) = algebraMap F K (indexedCoeff σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hAction4 s)
    have := hspec (X (leadingCoefficientSpace (NonunitCoeffIndex σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have hAlgNe2 : algebraMap F E (z o) ≠ 0 := hzEq
    simp [extendedCoordinates2, mul_vec_eq_of_cm_fixed_torsion, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have hSigmaVanish : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (hXiSpec.isOn_iff_of_chart_coordinates hσ).2 fun i => aeval_eq_zero_of_stageSlot σ ξ o hMemRange8 hsFamily hAevalZero14 i
  let H : AddSubgroup (G.RationalPoint2 E) :=
    { carrier := {b | Ξ.Specialises2 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact hSpecialises6
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha hSpecialises6 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P hSpecialises6 ha hSpecialises6
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hDataZ := zeroLocus_ker_aeval_infinite (E := E) hAdjoinTop4 hpos
    set Z := zeroLocus E (RingHom.ker (aeval leadCoeffs : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with hZDef
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval leadCoeffs q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.RationalPoint2 E, p.Has2 x ∧ Ξ.Specialises2 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [hLeadDef, hMemRange8])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.RationalPoint2 E, p.Has2 x :=
        importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval leadCoeffs (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact hCoordEq15.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, hLambdaEmpty, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hXiSpec hp hCoordEq15.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt hPoint4 using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := hPoint4 x hx
      obtain ⟨hpy, -, hyo⟩ := hPoint4 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.exists_finite_approx_smul hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have hDiffMem6 : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (hPoint4 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := hDataZ.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, hDiffMem6 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', heBound2⟩ := hσ i
    have := (hb : Ξ.Specialises2 E (P + b)) (map (algebraMap F E) (σ i)) e' (heBound2.map _)
      (by rw [aeval_map_algebraMap]; exact hSigmaVanish i)
    rwa [aeval_map_algebraMap] at this

end ArithmeticResults.LogCotangent2.heightBoundTransfer
