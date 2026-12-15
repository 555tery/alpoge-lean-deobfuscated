/- Reading edition
Combines generic lifts, subgroup decomposition, integral approximation and height
estimates to obtain cosets contained in a polynomial zero locus with bounded
representative height and extension degree.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Consequences.G.GenericLiftsPreservingNonvanishing
public import P.Consequences.B.BoundedRationalFunctionSpecialisation
public import P.Consequences.E.ExceptionalPlacesForIntegralCoordinates
public import P.Consequences.D.DegreeBoundForAdjoiningFiniteFamilies
public import P.Consequences.S.SpecialisationOfCosetContainment
public import P.Consequences.D.DerivationCriterionForBoundedRelations
public import P.Consequences.K.KernelDescentForDifferentialData
public import P.Consequences.C.CoordinateHeightsOverNumberFields
public import P.Consequences.N.NestedHeightEstimateReduction
public import P.Consequences.S.SpecialisationWithAlgebraicConstants

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace CosetListReduction

private theorem data_and_laws_of_size_mono2 {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) :
    S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5.mono h, hRelBound4⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize2 e w t) : QuotOfSize2 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem eval2_eq_zero_of_specialises {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises2 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let reindex2 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ reindex2 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem aeval_eq_zero_of_subalgebra_map {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem exists_bounded_coset_representative {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') (hT : QuantitativeInputs G)
    (hGEstimate : BoundedGenericLift G G') (hUnivPoint : BoundedUniversalPoint G) (hGEstimate2 : BoundedDifferentialBasis G) (derivExpansion : BoundedSubgroupDecomposition G)
    (hIntApprox : BoundedIntegralApproximation G) (hSLe7 : ValuativeChartBound G) (hSpecHeight : SpecialisedCoordinateHeightBound G) (S : ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsGenericPoint2 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (hSigmaAux5 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.RationalPoint2 S.E)
    (hP : P.Has2 fun l => algebraMap F S.E (z l)) (hSigmaAction3 : P.On2 σ) :
    ∃ (H : AddSubgroup (S.G.RationalPoint2 S.E)) (Q : S.G.RationalPoint2 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.SizedSubgroup2 (G'' g) H ∧ Q.Has2 (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.boundaryCount2 z + growthValue G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Good G := hIndexJ.1
  obtain ⟨hlt, -, -, hIterate, hsum, -⟩ := growth_closure_properties_hold G hG
  obtain ⟨o, hΛ, ho⟩ := hP.has_open_chart
  have hzEq : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with hxDef
  have hPx : P.Has2 x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.InChart2 o x := ⟨hΛ, by simp [x, hzEq], fun i => hPx.satisfies_equations S.homogeneous i⟩
  have hSigmaX : ∀ i, aeval x (σ i) = 0 := (hPx.isOn_iff_of_chart_coordinates hσ).1 hSigmaAction3
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hmLe5, hξ, hFixXi, hbasis, hLinIndep11, hspec, hActionAux⟩ :=
    exists_bounded_chart_lift hG hGEstimate S hS hSigmaAux5 hx hSigmaX le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨hasCubeInputSize, hPBound2⟩ : ∃ hasCubeInputSize : S.G.RationalPoint2 Ω, hasCubeInputSize.Has2 ξ :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.PointOfSize m hasCubeInputSize o ξ T := ⟨hξ, hPBound2, hbasis.1, hLinIndep11⟩
  have hS3 : S.DataAndLawsOfSize m θ := data_and_laws_of_size_mono2 hgm hS
  have hDataSize : S.DataAndLawsOfSize (G m) θ := data_and_laws_of_size_mono2 (hlt m).le hS3
  obtain ⟨C, ⟨Γ⟩⟩ := hGEstimate2 S m θ hS3 Ω hasCubeInputSize o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨segmentOutputExists, η, H, δ, o', b, T', hη, hQCAux, hTBound8, hSpecializes, hδ, hPointMem, hstab, hOutput2⟩ :=
    derivExpansion S (G m) θ hDataSize Ω C hasCubeInputSize o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, pt0, zetaZero, T₀, hDataZ, hZNondeg⟩ := hUnivPoint S m θ hS3 K o₁ ζ hgen
  obtain ⟨N, n, oDoublePrime, y, hNLeMul, hy, hint⟩ := hIntApprox S (G m) θ hDataSize K₀ Z pt0 zetaZero T₀ hDataZ hZNondeg Ω C hasCubeInputSize o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hAuxSpec2, hDiffSpec2, hDifferentialSpec⟩ := differential_data_of_compatible_values S C Γ hN n oDoublePrime y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := hIterate 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := hIterate 2 3 m m (by norm_num) le_rfl
  have hSumLeG3 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (hIterate 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 hNLeMul).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, hBoundAux5, hHeightEq6, coordFun⟩ := hSpecHeight S (G^[3] m) θ (data_and_laws_of_size_mono2 (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n oDoublePrime
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hSumLeG3 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptional_mono h13 (Γ.lamSpec i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => hAuxSpec2 j D i⟩) hDiffSpec2
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.1.trans hgm
  have hFour : G m ≤ G^[4] m := hIterate 1 4 m m (by norm_num) le_rfl
  have hTwentyFour : G (G m) ≤ G^[4] m := hIterate 2 4 m m (by norm_num) le_rfl
  have hOneLeM3 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hIterate 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : IndependentParameterField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let xiVec : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have hIndexCard3 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hCardLe43 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 hNLeMul hOneLeM3).1
    have hCube : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 hCube).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have product_le_saturatedFamily : EB.StructuralData (G^[4] m) xiVec := by
    refine ⟨hIndexCard3, hCardLe43, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono hFour
    · exact (alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono hTwentyFour
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, upperThreshold, hSAuxiliary, hSNe, hRBound, hRBound3, hCoverFst⟩ := hSLe7 EB (G^[4] m) S.r N S.ω.Λ xiVec product_le_saturatedFamily fun O hO hOAux => by
    obtain ⟨j, hj⟩ := hint O (fun c => algebra_map_mem_of_algebraic_rat O hO c) hOAux
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with hCast2
  set hxField : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with hxFieldDef
  set jInvariantFormula : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with hPointDef
  have hxF : hxField = fun i => algebraMap F S.E (jInvariantFormula i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : SpecializesPolynomialRelations S.E W hxField := by
    have h := specialises_with_constant (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let exists_homogeneous_form : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have hPowLe2 : G m ≤ G^[5] m := hIterate 1 5 m m (by norm_num) le_rfl
  have hPowerEstimate5 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have hGradedG : EB.StructuralData (G^[4] m) W := by
    refine ⟨hIndexCard3, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algOfSize_theta hS3 v).mono (((hlt m).le.trans hFour))
      · exact (Γ.size l).mono hFour
  have hquot : ∀ q, QuotOfSize2 (G^[5] m) W (exists_homogeneous_form q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (hOneLeM3.trans (hIterate 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : exists_homogeneous_form (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quot_of_size_mono hPowLe2 (Γ.lamSpec i b).2
    · exact quot_of_size_mono hPowerEstimate5 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ hGradedG
        ((alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono hTwentyFour) ((hy j).2.2.2.1 l).2)
    · exact quot_of_size_mono hPowLe2 (Γ.quot i)
    · refine ⟨X (some l), 1, ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (hOneLeM3.trans (hIterate 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose numPoly2 denPoly2 hqa hqb hqNonvanish hNumBound2 using hquot
  choose minPoly hMinPolySpec hLeadNe2 hEta3 using fun l => exists_bounded_relation_lead_ne_zero hu (hTBound8 l)
  let reindex2 : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let reindexedPolys := fun l => (minPoly l).map reindex2
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.2.2.1.trans hgm
  have hIndexCardLe : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have hgAux16 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp hgAux16).2.1
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hIterate 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNLeMul hrLe10).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (hIterate 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (hIterate 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hFiveLeSix : G^[5] m ≤ G^[6] m := hIterate 5 6 m m (by norm_num) le_rfl
    linarith
  have hIterateLe : G^[5] m ≤ G^[50] m := hIterate 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' hPow26
    have h6 := (hsum 6 m _ _ (hIterate 5 6 m m (by norm_num) le_rfl) hPow26).1
    have h7 := (hsum 7 m _ _ h6 (hIndexCardLe.trans (hIterate 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := hIterate 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval hxField (denPoly2 q) ≠ 0 := fun q => hActionAux _ ((hqb q).mono hIterateLe) (hqNonvanish q)
  have hR : ∀ l, (reindexedPolys l).eval₂ (aeval exists_homogeneous_form).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval exists_homogeneous_form).toRingHom.comp reindex2 =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval exists_homogeneous_form (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (minPoly l) (η l) (hEta3 l)
  have hlead : ∀ l, aeval (fun q => aeval hxField (numPoly2 q) / aeval hxField (denPoly2 q)) (reindexedPolys l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine specialise_quotients_aeval_ne_zero hG (hM _ (hIterate 2 6 m m (by norm_num) le_rfl)) W hxField hActionAux numPoly2 denPoly2 (fun q => ⟨hqa q, hqb q⟩) exists_homogeneous_form hqNonvanish hNumBound2 _
      (((hMinPolySpec l).2 _).rename _) ?_
    change aeval exists_homogeneous_form (rename (Sum.inr ∘ Sum.inl) (minPoly l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (exists_homogeneous_form ∘ (Sum.inr ∘ Sum.inl)) (minPoly l).leadingCoeff = algebraMap C Ω (aeval Γ.u (minPoly l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => hLeadNe2 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, hWAux5, hwAux5, hEtaAux2, hPhiMem10, hφw, hSpecialization12⟩ :=
    exists_specialisation_of_roots W hxField hWx numPoly2 denPoly2 exists_homogeneous_form hbx hNumBound2 (fun l => algebraMap C Ω (η l)) reindexedPolys hR hlead
  have hDecomp8 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval hxField p = algebraMap F S.E (aeval jInvariantFormula p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let pushForward : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval jInvariantFormula (numPoly2 q) / aeval jInvariantFormula (denPoly2 q)
  have hPhiEq5 : ∀ q, φ ⟨exists_homogeneous_form q, hwAux5 q⟩ = algebraMap F S.E (pushForward q) := fun q => by rw [hφw q, hDecomp8, hDecomp8, map_div₀]
  have hSpec27 : Specialises2 exists_homogeneous_form pushForward := specialises_of_common_coordinates A φ exists_homogeneous_form hwAux5 pushForward hPhiEq5
  have hNonzero : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → Bounded2 g'' f → aeval exists_homogeneous_form f ≠ 0 →
      aeval pushForward f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine specialise_quotients_aeval_ne_zero hG (hM g'' hg) W hxField hActionAux numPoly2 denPoly2 (fun q => ⟨hqa q, hqb q⟩) exists_homogeneous_form hqNonvanish hNumBound2 f hf hfw ?_
    have e : (fun q => aeval hxField (numPoly2 q) / aeval hxField (denPoly2 q)) = algebraMap F S.E ∘ pushForward :=
      funext fun q => by rw [Function.comp_apply, hDecomp8, hDecomp8, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have hRatio10 : ∀ l, pushForward (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← hPhiEq5]; exact hPhiMem10 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => pushForward (Sum.inl i)
  have hRegion2 : Specialises2 W' x' := by
    intro f hf
    have h := hSpec27 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have hCoeffLe5 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hIterate 4 5 m m (by norm_num) le_rfl
  have hNotExceptional4 : aeval x' hh ≠ 0 := by
    have h := hNonzero (rename Sum.inl hh) (G (G^[3] m)) (hCoeffLe5.trans (hIterate 5 6 m m (by norm_num) le_rfl)) (hBoundAux5.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => hHeightEq6 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let hEqS : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have hXiEq4 : xiVec = exists_homogeneous_form ∘ hEqS := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have hSpecComp : Specialises2 xiVec (pushForward ∘ hEqS) := by
    intro f hf
    have h := hSpec27 (rename hEqS f) (by rw [aeval_rename, ← hXiEq4]; exact hf)
    rwa [aeval_rename] at h
  have hEvalNe13 : aeval (pushForward ∘ hEqS) hpS ≠ 0 := by
    have h := hNonzero (rename hEqS hpS) (G (G^[4] m)) (hPowerEstimate5.trans (hIterate 5 6 m m (by norm_num) le_rfl)) (hSAuxiliary.rename _) (by rw [aeval_rename, ← hXiEq4]; exact hSNe)
    rwa [aeval_rename] at h
  obtain ⟨WeightControlled, hTPow5, hLogSumBound9⟩ := exists_bad_places_boundary_count_bound S.ω z hΛ hzEq upperThreshold hRBound
  have hIntegral44 : ∀ v ∉ WeightControlled, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v hWitness
    obtain ⟨hvAux3, hSupport3⟩ := hTPow5 v hWitness
    have e : (fun l => (pushForward ∘ hEqS) (none, l)) = fun l => z l / z o := funext fun l => hRatio10 l
    obtain ⟨j, hj⟩ := hCoverFst F (pushForward ∘ hEqS) hSpecComp hEvalNe13 v hvAux3 (by rw [e]; exact hSupport3)
    exact ⟨j, hj⟩
  have hbound := coordFun F x' hRegion2 hNotExceptional4 WeightControlled hIntegral44
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), Specialises2 (exists_homogeneous_form ∘ e) (pushForward ∘ e) := by
    intro ι₀ e f hf
    have h := hSpec27 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let secondStandardForm : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have hCardBound8 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hIterate 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNLeMul hrLe10).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (hIterate 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose baseParam hCoeffBounded hExistsCoeff hEachNondegenerate using fun i => exists_bounded_reverse_relation hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) hCardBound8
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono hTwentyFour) (fun D hD => hDifferentialSpec D fun j l => hD (j, l)) i
  have hSixBound4 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have hHtBound4 : ∀ i, StatementData.ht (pushForward (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, StatementData.ht (pushForward (secondStandardForm q))) := by
    intro i
    refine root _ F _ (fun q => pushForward (secondStandardForm q)) _ (baseParam i) (hCoeffBounded i) ?_ ?_
    · obtain ⟨k, hk⟩ := hExistsCoeff i
      refine ⟨k, ?_⟩
      have h := hNonzero (rename secondStandardForm ((baseParam i).coeff k)) _ hSixBound4 (((hCoeffBounded i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have hOmegaPos := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (baseParam i) (Γ.u i) (hEachNondegenerate i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) secondStandardForm)
      rw [show exists_homogeneous_form ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) secondStandardForm) =
          fun o => o.elim (exists_homogeneous_form (Sum.inr (Sum.inl i))) (exists_homogeneous_form ∘ secondStandardForm) from funext fun o => by cases o <;> rfl,
        show pushForward ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) secondStandardForm) =
          fun o => o.elim (pushForward (Sum.inr (Sum.inl i))) (pushForward ∘ secondStandardForm) from funext fun o => by cases o <;> rfl] at hs
      exact eval2_eq_zero_of_specialises hs (baseParam i) hOmegaPos
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), hEtaAux2 l⟩
  have hEvalComp6 : (fun q => φ ⟨exists_homogeneous_form q, hwAux5 q⟩) = algebraMap F S.E ∘ pushForward := funext hPhiEq5
  have hQuotEq2 : (fun q => aeval hxField (numPoly2 q) / aeval hxField (denPoly2 q)) = algebraMap F S.E ∘ pushForward :=
    funext fun q => by rw [Function.comp_apply, hDecomp8, hDecomp8, map_div₀]
  have hlCast : ∀ l, aeval pushForward (reindexedPolys l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [hQuotEq2, aeval_algebraMap_apply, h0, map_zero]
  have hRootEval6 : ∀ l, Polynomial.aeval (e l) ((reindexedPolys l).map (aeval pushForward).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) pushForward).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨exists_homogeneous_form q, hwAux5 q⟩).toRingHom := by
      rw [hEvalComp6]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval pushForward p) = aeval (algebraMap F S.E ∘ pushForward) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact hSpecialization12 l
  obtain ⟨F', hF', hDegF, hdeg⟩ := exists_number_field_degree_le_prod e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => hlCast l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) pushForward).toRingHom (hlCast l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (hMinPolySpec l).1), hRootEval6 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, hDegF l⟩
  have hRelTransfer : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have hMapRel2 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aeval_eq_zero_of_subalgebra_map A φ (fun l => algebraMap C Ω (η l)) hEtaAux2 _ hMapRel2
    rwa [aeval_map_algebraMap] at h
  have heO : e o = 1 := by
    have h := hRelTransfer (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.RationalPoint2 S.E, Q.Has2 e :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous (fun i => hRelTransfer _ (hη.2.2 i))
      ⟨o, hη.1, by rw [heO]; exact one_ne_zero⟩
  have hCompAux3 : P.Has2 fun l => φ ⟨ξ l, hWAux5 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, hWAux5 (some l)⟩) = x := funext fun l => hPhiMem10 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, hQEvalNeZero2⟩ := specialise_coset_containment S hPBound2 hQCAux hSpecializes (by rw [← hδ]; exact hPointMem) hstab hσ
    ((hPBound2.isOn_iff_of_chart_coordinates hσ).2 hFixXi) A φ (fun l => hWAux5 (some l)) hEtaAux2 hCompAux3 hQ
  obtain ⟨hlt', -, -, hIterMono, -⟩ := growth_closure_properties_hold G' hJ'.1
  have hGLe12 : ∀ b, G' b ≤ G'' b := fun b =>
    (hIterMono 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (hIterMono 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((hIterate i 50 m m hi le_rfl).trans hmLe5).trans (hGLe12 g)
  have hAux2 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => hIterate i 10 m m hi le_rfl
  haveI := hF'
  let hShiftNondeg2 : Fin Γ.a → F := fun i => pushForward (Sum.inr (Sum.inl i))
  have hYQHeight : ∀ l, StatementData.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, StatementData.ht (hShiftNondeg2 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (hShiftNondeg2 i)) (yQ l) (minPoly l) (hMinPolySpec l) ?_ ?_
    · simpa only [ht_algebra_map] using h
    · refine ⟨(minPoly l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ hShiftNondeg2) (minPoly l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := hlCast l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval pushForward (rename (Sum.inr ∘ Sum.inl) (minPoly l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have e3 : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (hShiftNondeg2 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨exists_homogeneous_form q, hwAux5 q⟩).toRingHom.comp reindex2 := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ hShiftNondeg2) p) =
          aeval (fun q => φ ⟨exists_homogeneous_form q, hwAux5 q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, hEvalComp6,
          ← aeval_algebraMap_apply]
        rfl
      rw [e3, ← Polynomial.eval₂_map]
      exact hSpecialization12 l
  have hFinrank8 : finrank F F' ≤ G^[3] m := by
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hIterate 1 2 m m (by norm_num) le_rfl))
    have hPowBound8 : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl hrLe10).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := hdeg
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := hPowBound8
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    hOutput2.2.1, hOutput2.1.2.1, hOutput2.2.2.1, fun l => (hOutput2.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← hPointMem]; rfl⟩, hQ, hPQ, hQEvalNeZero2, ?_, ?_⟩
  · exact hFinrank8.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with hdDef2
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.boundaryCount2 z := by
    unfold importedLogForms.boundaryCount2
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hHeight : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ StatementData.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have hYNonneg : 0 ≤ ∑ q, StatementData.ht (pushForward (secondStandardForm q)) := Finset.sum_nonneg fun _ _ => hHeight _
  have hU3 : 0 ≤ ∑ i, StatementData.ht (hShiftNondeg2 i) := Finset.sum_nonneg fun _ _ => hHeight _
  have hY : (d : ℝ) * ∑ q, StatementData.ht (pushForward (secondStandardForm q)) ≤ (G^[10] m : ℝ) * (S.ω.boundaryCount2 z + d * Real.log upperThreshold) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hEstimate12 : (d : ℝ) * ∑ q, StatementData.ht (pushForward (secondStandardForm q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (pushForward (secondStandardForm q)) / d) = _
      field_simp
      rfl
    have hSumHeight3 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log upperThreshold := Real.log_nonneg (by exact_mod_cast hRBound)
    have hGCube : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (hAux2 4 (by norm_num)))
    have hGMono : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (hAux2 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.boundaryCount2 z + d * Real.log upperThreshold := by positivity
    have hT0 := mul_le_mul_of_nonneg_left hLogSumBound9 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have hT1 := mul_le_mul_of_nonneg_right hGCube hcs
    have hUpperBound := mul_le_mul_of_nonneg_right hGMono (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [hEstimate12]
    linarith [hSumHeight3, hbound]
  have hU : ∑ i, StatementData.ht (hShiftNondeg2 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, StatementData.ht (pushForward (secondStandardForm q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (hAux2 7 (by norm_num))
    calc ∑ i, StatementData.ht (hShiftNondeg2 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, StatementData.ht (pushForward (secondStandardForm q))) :=
          Finset.sum_le_sum fun i _ => (hHtBound4 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, StatementData.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, StatementData.ht (hShiftNondeg2 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (hAux2 3 (by norm_num))
    calc ∑ l, StatementData.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, StatementData.ht (hShiftNondeg2 i)) :=
          Finset.sum_le_sum fun l _ => (hYQHeight l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, StatementData.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, StatementData.ht (yQ l) := log_height_le_degree_mul_sum_ht yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (hAux2 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (hAux2 1 (by norm_num)))
  have hR' : upperThreshold ≤ G^[10] m := hRBound3.trans (hPowerEstimate5.trans (hAux2 5 (by norm_num)))
  exact nested_bound_of_iterated_lifts hIndexJ hJ' hmLe5 hc hD (hFinrank8.trans (hAux2 3 (by norm_num))) ha hn hRBound hR' hY hU hV hL

end CosetListReduction

open CosetListReduction in
theorem bounded_coset_list_reduction : CosetListReduction := by
  intro G G' G'' hIndexJ hJ' hT hGEstimate hUnivPoint hGEstimate2 derivExpansion hIntApprox hSLe7 hSpecHeight g k _ _ θ r ι ι' _ ρ hρ ω G₀ homogeneous_eq_span_variable_pow hClosed4 hsize hDistEq K _ _ o ζ
    hgen σ hσ hSigmaAux5 F E _ _ _ _ _ _ _ _ z P hP hSigmaAction3
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact exists_bounded_coset_representative hIndexJ hJ' hT hGEstimate hUnivPoint hGEstimate2 derivExpansion hIntApprox hSLe7 hSpecHeight ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_eq_span_variable_pow, hClosed4, E⟩
    ⟨inferInstance, hsize, hDistEq⟩ K o ζ hgen hσ hSigmaAux5 F z P hP hSigmaAction3

end ArithmeticResults.LogCotangent2
