/- Reading edition
Combines generic lifts, differential bases, integral approximations and height estimates
to obtain coset representatives with bounded field degree and logarithmic height.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.C.CosetHeightBoundWithoutBoundary
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.B.BoundedChartArithmetic
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.S.SplitVariablePolynomialSizeBounds
public import P.Consequences.G.GenericLiftsPreservingNonvanishing
public import P.Consequences.S.SpecialisationWithAlgebraicConstants
public import P.Consequences.D.DerivationCriterionForBoundedRelations
public import P.Consequences.K.KernelDescentForDifferentialData
public import P.Consequences.D.DegreeBoundForAdjoiningFiniteFamilies
public import P.Consequences.C.CoordinateHeightsOverNumberFields
public import P.Consequences.L.LocalSpecialisationsAndRootExtensions
public import P.Consequences.B.BoundedCoordinatesForPointMultiples
public import P.Consequences.D.DivisibleStabilizersOfMultiples
public import P.Consequences.I.InvariantFibersOfRationalFunctions
public import P.Consequences.D.DerivationCriteriaForBoundedRelations
public import P.Consequences.S.SpecialisingNormalizedMultiples
public import P.Consequences.F.FixedFieldsAndArithmeticCoordinates
public import P.Consequences.D.DerivationVanishingOnFrameCoordinates
public import P.Consequences.S.SpecialisationDifferencesAndTranslates
public import P.Consequences.B.BoundedFrameRelationsAndSpecialisation
public import P.Consequences.N.NumberFieldDegreeAndHeightOfRoots

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta CosetListReduction
theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem alg_of_size_aeval_of_bounded {G : ℕ → ℕ} (hG : Size2.QuotientClosure G) (E : IndependentParameterField) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : Bounded2 g q) : AlgOfSize2 (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, Size2.SpanBounds.bounded_one.mono (Nat.zero_le g), by simp, by simp⟩

theorem specializes_polynomial_relations_of_alg_hom2 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : SpecializesPolynomialRelations E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem alg_of_size_of_exceptional_const {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : Exceptional2 g fun _ : Unit => c) : AlgOfSize2 g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem linear_bound_of_nested_estimates {y f r1 c1 s S₁ f₁ c2 D₁ finiteness_branch_of_auxiliary_results L slotLabels : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (hfNeZero2 : 0 ≤ f)
    (hf : f ≤ slotLabels) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (hcBound3 : 0 ≤ c2) (hDBound : D₁ ≤ finiteness_branch_of_auxiliary_results * L) (hL : 1 ≤ L) :
    y ≤ slotLabels * (r1 * (c1 * (1 + c2 * (1 + finiteness_branch_of_auxiliary_results)))) * L := by
  have h1 : s ≤ c2 * (1 + finiteness_branch_of_auxiliary_results) * L := by
    have hMulEvalBound : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + finiteness_branch_of_auxiliary_results * L) := mul_le_mul_of_nonneg_left (by linarith) hcBound3
    have h3 : c2 * (1 + finiteness_branch_of_auxiliary_results * L) ≤ c2 * (1 + finiteness_branch_of_auxiliary_results) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + finiteness_branch_of_auxiliary_results)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ slotLabels * (r1 * (c1 * ((1 + c2 * (1 + finiteness_branch_of_auxiliary_results)) * L))) := by
    have h6 : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ slotLabels * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf h6
      _ ≤ slotLabels * (r1 * (c1 * ((1 + c2 * (1 + finiteness_branch_of_auxiliary_results)) * L))) := by
        have hcFour : 0 ≤ slotLabels := hfNeZero2.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = slotLabels * (r1 * (c1 * (1 + c2 * (1 + finiteness_branch_of_auxiliary_results)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem exists_coset_with_degree_and_height_bounds {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') (hT : QuantitativeInputs G)
    (hGEstimate : BoundedGenericLift G G') (hGAux3 : BoundedUniversalPoint G) (hMLe4 : BoundedIntegerPointCombination G) (hFE : BoundedUniformFrameExistence G)
    (hSqrtBound2 : BoundedArithmeticDifferenceMultiple G) (hGEstimate2 : BoundedDifferentialBasis G) (hApproximation : BoundedIntegralApproximation G) (hTH : SpecialisedCoordinateHeightBound G)
    (hAEstimate : AdjoinDegreeAndDiscriminantBound G) (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsGenericPoint2 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (hSigmaAux5 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.RationalPoint2 S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (hSigmaAction3 : P.On2 σ) (hn : n ≠ 0) (hz : (n • P).Has2 fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.RationalPoint2 S.E)) (Q : S.G.RationalPoint2 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.SizedSubgroup2 (G'' (g + finrank ℚ F)) H ∧ Q.Has2 (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Good G := hIndexJ.1
  obtain ⟨hlt, -, -, hIterate, hsum, -⟩ := growth_closure_properties_hold G hG
  set d := finrank ℚ F with hdDef2
  obtain ⟨o, x, hx, hPx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  have hSigmaX : ∀ i, aeval x (σ i) = 0 := (hPx.isOn_iff_of_chart_coordinates hσ).1 hSigmaAction3
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hmLe5, hξ, hFixXi, hbasis, hLinIndep11, hspec, hActionAux⟩ :=
    exists_bounded_chart_lift hG hGEstimate S hS hSigmaAux5 hx hSigmaX (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨hasCubeInputSize, hPBound2⟩ : ∃ hasCubeInputSize : S.G.RationalPoint2 Ω, hasCubeInputSize.Has2 ξ :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.PointOfSize m hasCubeInputSize o ξ T := ⟨hξ, hPBound2, hbasis.1, hLinIndep11⟩
  have hS3 : S.DataAndLawsOfSize m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have CanMatch : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => hIterate i j m m hij le_rfl
  have hGOne : m ≤ G m := (hlt m).le
  obtain ⟨K₀, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, Z, pt0, zetaZero, T₀, hDataZ, hZNondeg⟩ := hGAux3 S m θ hS3 K o₁ ζ hgen
  have hAStep : S.BoundedDataWithUniversalPoint (G m) θ := ⟨hS3.mono hGOne, hΛ, K₀, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, Z, pt0, zetaZero, T₀, hDataZ, hZNondeg⟩
  obtain ⟨Ψ⟩ := hFE S m θ hS3 Ω hasCubeInputSize o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have hFinrankEq4 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [hFinrankEq4]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [hFinrankEq4]
    have h1 : finrank S.k F ≤ d := by
      rw [hdDef2, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans hGOne))
  obtain ⟨V, R, hV, hVBound3, hRBound, hRBound3, hRRelation⟩ := hSqrtBound2 S (G m) θ hAStep Ω hasCubeInputSize o ξ T Ψ F₀ inferInstance hF₀
  have hBoundedSpec : ∀ e, e ≤ G^[50] m → ImportedGeneralCase e ξ T x := fun e he => general_case_of_bounded_nonvanishing hspec hbasis.1 fun H hH hW => by
    have h := hActionAux (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.act2 τ (n • P) = n • P := by
    intro τ hτ
    have h := arithmetic_action_has_coords S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have hAction : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.act2 τ P - P) ∈ Ψ.H :=
    hRRelation P x n hPx (hBoundedSpec _ (CanMatch 2 50 (by norm_num))) hn hfix
  have hHalfBound : m ≤ G^[2] m := CanMatch 0 2 (by norm_num)
  obtain ⟨o', combined, T', hWitnessSpec10, hTransBasis5, hCombinedSize⟩ := exists_bounded_nsmul_with_tr_basis hT hMLe4 hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans hHalfBound)) (hSP.mono hHalfBound) hbasis hRBound hRBound3
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (CanMatch 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := hGEstimate2 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • hasCubeInputSize) o' combined T' hWitnessSpec10 hTransBasis5
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, oDoublePrime, y, hNLeMul, hy, hint⟩ := hApproximation S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z pt0 zetaZero T₀
    (hDataZ.mono (CanMatch 1 5 (by norm_num))) hZNondeg Ω C (R • hasCubeInputSize) o' combined Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', hWitnessSpec10.1.1, by rw [hWitnessSpec10.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hAuxSpec2, hDiffSpec2, hDifferentialSpec⟩ := differential_data_of_compatible_values S C Γ hN nn oDoublePrime y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, hXiMem, hPhiXiEq, hunit, hloc⟩ := nonempty_local_of_prime ξ x hspec
  have hNonzeroBound : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → AlgOfSize2 e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => specialisation_ne_zero_of_alg_of_size (hBoundedSpec e he) hbasis.1 φ hloc a hs h0
  let EB : IndependentParameterField := ⟨Ω, T, fun t : T => ξ t, (S.algebraic_independent_iff_rat _).1 hbasis.1⟩
  have hMAux8 : Size2.ArithmeticSizeBounds G := hT.1.1
  have hCompAux3 : P.Has2 fun l => φ ⟨ξ l, hXiMem l⟩ := by
    convert hPx using 1
    exact funext hPhiXiEq
  obtain ⟨hCombinedMem, hHasRel⟩ := specialise_normalized_nsmul_coords S φ hunit hXiMem hPBound2 hCompAux3 R hWitnessSpec10.2.1 hWitnessSpec10.1.2.1 fun a l haLe4 => by
    have hNonzero : combined l ≠ 0 := right_ne_zero_of_mul_eq_one haLe4
    have ha : (a : Ω) = (combined l)⁻¹ := eq_inv_of_mul_eq_one_left haLe4
    refine hNonzeroBound a (G^[4] m) (CanMatch 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero hNonzero)
    rw [ha]
    exact ((hMAux8 EB _ _ _ (hCombinedSize l) (hCombinedSize l)).2.2.2.1 : AlgOfSize2 (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hData4, -⟩ := hS
    exact hData4.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => combined t
  let EB' : IndependentParameterField := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) combined
  have hFiveLeSix : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (CanMatch 5 6 (by norm_num))
  have hGradedW : EB'.StructuralData (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := CanMatch 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.algOfSize_theta (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono hFiveLeSix
  have hquot : ∀ j l, QuotOfSize2 (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ hGradedW ((alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose auxWidth hDegBound7 hqa hqb hqNe2 hqEq using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨combined l, hCombinedMem l⟩
  let AlgebraicOrbits : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨combined l, hCombinedMem l⟩
  let extPoint : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have hWAux5 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval AlgebraicOrbits q : A) : Ω) = aeval W' q := fun q => by
    have h := map_aeval_int A.val.toRingHom AlgebraicOrbits q
    have e : A.val.toRingHom ∘ AlgebraicOrbits = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have hPhiAeval2 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval AlgebraicOrbits q) = aeval extPoint q := fun q => by
    have h := map_aeval_int φ.toRingHom AlgebraicOrbits q
    have e : φ.toRingHom ∘ AlgebraicOrbits = extPoint := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have hWSize : ∀ l, AlgOfSize2 (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.algOfSize_theta (hS.mono (hgk 7)) _
    · exact (hCombinedSize l).mono (CanMatch 3 7 (by norm_num))
  have hPhiNe3 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval AlgebraicOrbits q) ≠ 0 := fun q hq h0 =>
    hNonzeroBound _ (G^[8] m) (CanMatch 8 50 (by norm_num))
      (by rw [hWAux5, ← hsucc 7]; exact alg_of_size_aeval_of_bounded hT.1.2.1 EB W' hWSize q hq) (by rw [hWAux5]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (hPhiNe3 _ (hqb j l) (hqNe2 j l))
    have hu' : ((u : A) : Ω) = aeval W' (hDegBound7 j l) := by rw [hu, hWAux5]
    have e : algebraMap C Ω (y j l) = ((aeval AlgebraicOrbits (auxWidth j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, hWAux5, ← hqEq j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval extPoint (auxWidth j l) / aeval extPoint (hDegBound7 j l) := fun j l => by
    have hb := hPhiNe3 _ (hqb j l) (hqNe2 j l)
    rw [hPhiAeval2] at hb
    rw [eq_div_iff hb, ← hPhiAeval2, ← hPhiAeval2, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hWAux5, hWAux5, mul_comm]
    exact hqEq j l
  let lamSet : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ lamSet
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hData4, -⟩ := hS
    exact hData4.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : BoundedExceptionalSet (G^[7] m) V₁ := by
    have hLamBound : BoundedExceptionalSet (G^[6] m) lamSet := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have hgLeIterate3 : S.ω.g ≤ G^[5] m := hg1.trans (CanMatch 0 5 (by norm_num))
        calc lamSet.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp hgLeIterate3).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.lamSpec ib.1 ib.2).1.mono hFiveLeSix
    have hVBound4 : BoundedExceptionalSet (G^[6] m) V := hV.mono (CanMatch 2 6 (by norm_num))
    exact (hVBound4.union2 hLamBound).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨hBoundF2, hDegreeAux, hExtSpec⟩ := hAEstimate (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with hExpansion9
  have hH : Ψ.H ≤ S.specialisationStabilizer (R • hasCubeInputSize) := le_stabilizer_nsmul_of_divisible S Ψ.le Ψ.exists_semiabelian_pow_eq hRBound
  have hXOne2 : x' o' = 1 := by
    change φ ⟨combined o', hCombinedMem o'⟩ = 1
    rw [show (⟨combined o', hCombinedMem o'⟩ : A) = 1 from Subtype.ext hWitnessSpec10.1.2.1, map_one]
  have hSpecializes4 : SpecializesPolynomialRelations S.E combined x' := specializes_polynomial_relations_of_alg_hom2 A φ combined hCombinedMem
  have hTMem7 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine mem_of_fixed_by_aut_over_intermediate F₁ fun τ hτ => ?_
    let tauAlg : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have hkStep : tauAlg ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := hAction tauAlg hkStep fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.act2 tauAlg (R • P) = R • P + R • (S.act2 tauAlg P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have hTransformed : (R • P + R • (S.act2 tauAlg P - P)).Has2 fun l => τ (x' l) := by
      rw [← hact]
      exact arithmetic_action_has_coords S tauAlg hHasRel
    have hTauFix4 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := tauAlg.commutes θ
    have hTauAux4 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval extPoint q) := fun q => by
      have h := map_aeval_int (τ : S.E →+* S.E) extPoint q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ extPoint := funext fun i => by
        rcases i with _ | l
        · exact hTauFix4.symm
        · rfl
      rw [show τ (aeval extPoint q) = (τ : S.E →+* S.E) (aeval extPoint q) from rfl, h, e]
    have hbx : aeval extPoint (hDegBound7 j l) ≠ 0 := by rw [← hPhiAeval2]; exact hPhiNe3 _ (hqb j l) (hqNe2 j l)
    have key := aeval_div_eq_of_invariant_fibers S C Γ hH Ψ.exists_semiabelian_pow_eq (y j l).2 (by rw [mul_comm]; exact hqEq j l) hHasRel hSpecializes4
      hs hTransformed (by rw [hXOne2, map_one]) hbx (by rw [hTauAux4]; exact (map_ne_zero _).2 hbx)
    rw [hTauAux4, hTauAux4] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have hSizeLe12 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := hFiveLeSix; omega
    have h2 : N ≤ G^[6] m := hNLeMul.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have hConstPowLe : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (CanMatch 6 7 (by norm_num))
  obtain ⟨hh, hBoundAux5, hHeightEq6, coordFun⟩ := hTH S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn oDoublePrime
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hSizeLe12 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono hConstPowLe)
    (fun i => (Γ.lamSpec i.1 i.2).1.mono (hFiveLeSix.trans (CanMatch 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans hConstPowLe, (hy j).2.2.1, fun D i => hAuxSpec2 j D i⟩) hDiffSpec2
  have hYSize2 : ∀ j l, AlgOfSize2 (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ hWSize ⟨auxWidth j l, hDegBound7 j l, hqa j l, hqb j l, hqNe2 j l, hqEq j l⟩
  have hThetaMem12 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have hLamMem4 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, hThetaMem12⟩ (Sum.elim (fun ib => ⟨_, hLamMem4 ib.1 ib.2⟩) fun jacobian_eq_prod_mul_log_jacobian => ⟨_, hTMem7 jacobian_eq_prod_mul_log_jacobian.1 jacobian_eq_prod_mul_log_jacobian.2⟩)
  let ComplexDegreeBound : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have hBoundMem : ∀ i, algebraMap C Ω (ComplexDegreeBound i) ∈ A := fun i => by
    rcases i with _ | (ib | jacobian_eq_prod_mul_log_jacobian)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA jacobian_eq_prod_mul_log_jacobian.1 jacobian_eq_prod_mul_log_jacobian.2
  have hPhiBound10 : ∀ i, φ ⟨_, hBoundMem i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | jacobian_eq_prod_mul_log_jacobian)
    · have e : (⟨_, hBoundMem none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, hBoundMem (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have hSpecialises4 : Specialises2 ComplexDegreeBound x₁ := by
    intro f hf
    refine specialises_of_common_coordinates A φ (fun i => algebraMap C Ω (ComplexDegreeBound i)) hBoundMem x₁ hPhiBound10 f ?_
    have h := map_aeval_int (algebraMap C Ω) ComplexDegreeBound f
    rw [hf, map_zero] at h
    exact h.symm
  have hBoundSize : ∀ i, AlgOfSize2 (G^[8] m) EB.y (algebraMap C Ω (ComplexDegreeBound i)) := fun i => by
    rcases i with _ | (ib | jacobian_eq_prod_mul_log_jacobian)
    · change AlgOfSize2 _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algOfSize_theta (hS.mono (hgk 8)) _
    · change AlgOfSize2 _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.lamSpec ib.1 ib.2).1
      refine alg_of_size_of_exceptional_const _ ⟨H, h0, hb.mono (hFiveLeSix.trans (CanMatch 6 8 (by norm_num))), ?_⟩
      have h := map_aeval_int (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact hYSize2 jacobian_eq_prod_mul_log_jacobian.1 jacobian_eq_prod_mul_log_jacobian.2
  have hEvalNe10 : aeval x₁ hh ≠ 0 := by
    have hOmegaPos : aeval (fun i => algebraMap C Ω (ComplexDegreeBound i)) hh ≠ 0 := by
      have h := map_aeval_int (algebraMap C Ω) ComplexDegreeBound hh
      change aeval (algebraMap C Ω ∘ ComplexDegreeBound) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 hHeightEq6
    have hmem : aeval (fun i => algebraMap C Ω (ComplexDegreeBound i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (ComplexDegreeBound i)) hh = ((aeval (fun i => (⟨_, hBoundMem i⟩ : A)) hh : A) : Ω) :=
        (map_aeval_int A.val.toRingHom (fun i => (⟨_, hBoundMem i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := hNonzeroBound ⟨_, hmem⟩ (G^[9] m) (CanMatch 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact alg_of_size_aeval_of_bounded hT.1.2.1 EB _ hBoundSize hh (hBoundAux5.mono (hsucc 7 ▸ le_rfl))) hOmegaPos
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, hBoundMem i⟩ : A)) hh :=
      Subtype.ext (map_aeval_int A.val.toRingHom (fun i => (⟨_, hBoundMem i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := map_aeval_int φ.toRingHom (fun i => (⟨_, hBoundMem i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, hBoundMem i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext hPhiBound10
    rw [h2, e2, ← map_aeval_int] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := coordFun F₁ x₁ hSpecialises4 hEvalNe10 ∅ fun v _ => ⟨⟨0, hN⟩,
    integral_at_finite_place_of_empty hΛ v (o := oDoublePrime ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (oDoublePrime ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have hCardLe8 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have hT1 : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (CanMatch 0 7 (by norm_num)))
    have hNLe4 : N ≤ G^[6] m := hNLeMul.trans (hsucc 5).le
    have hRatioPowMix : S.r + 1 ≤ G^[6] m := hr1.trans (CanMatch 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ hNLe4 hRatioPowMix).2.1
    have hAuxBound : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ hT1 h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (CanMatch 1 8 (by norm_num))
    exact (hsum 8 m _ _ hAuxBound h1).1
  choose UniformPowerComparison hComparison28 hNonvanish3 hRadius2 using fun l => exists_bounded_frame_coord_relations hT hG S Ψ hRBound C Γ y hDifferentialSpec EB.indep hCardLe8
    (fun j l => (hYSize2 j l).mono (CanMatch 8 9 (by norm_num))) (fun l => (Ψ.has_transfer.2.2 l).mono (CanMatch 1 9 (by norm_num))) l
  obtain ⟨A', hAPrime, φ', hEtaMem4, hLimit4⟩ := extend_specialisation_of_alg_of_size (hBoundedSpec (G m) (CanMatch 1 50 (by norm_num))) A φ hunit hXiMem
    hPhiXiEq EB.indep Ψ.η Ψ.has_transfer.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, hEtaMem4 l⟩
  have hXiMemA : ∀ l, ξ l ∈ A' := fun l => hAPrime (hXiMem l)
  have hPhiXi2 : ∀ l, φ' ⟨ξ l, hXiMemA l⟩ = x l := fun l => (hLimit4 ⟨ξ l, hXiMem l⟩).trans (hPhiXiEq l)
  have hRelTransfer : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := specializes_polynomial_relations_of_alg_hom2 A' φ' Ψ.η hEtaMem4 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have heO : e o = 1 := by
    have h := hRelTransfer (X o - 1) (by simp [Ψ.has_transfer.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.RationalPoint2 S.E, Q.Has2 e :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous (fun i => hRelTransfer _ (Ψ.has_transfer.1.2.2 i))
      ⟨o, Ψ.has_transfer.1.1, by rw [heO]; exact one_ne_zero⟩
  have hPHas : P.Has2 fun l => φ' ⟨ξ l, hXiMemA l⟩ := by
    convert hPx using 1
    exact funext hPhiXi2
  obtain ⟨hPQ, hQEvalNeZero2⟩ := sub_mem_and_translates_on S φ' hPBound2 Ψ.has_transfer.2.1 hXiMemA hEtaMem4 Ψ.hHyp3 Ψ.le hσ ((hPBound2.isOn_iff_of_chart_coordinates hσ).2 hFixXi) hPHas hQ
  let hTendstoF : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, hTMem7 q.1 q.2⟩
  let Y_eq_A : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have hValComp2 : A.val.toRingHom.comp (aeval Y_eq_A).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [Y_eq_A])
  have hPhiComp3 : φ.toRingHom.comp (aeval Y_eq_A).toRingHom = (aeval fun q => (hTendstoF q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [Y_eq_A, hTendstoF, t])
  have hBezout2 : ∀ l, (UniformPowerComparison l).eval₂ (aeval fun q => (hTendstoF q : S.E)).toRingHom (e l) = 0 := fun l => by
    let liftA : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, hAPrime (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval liftA).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [liftA])
    have h2 : φ'.toRingHom.comp (aeval liftA).toRingHom = (aeval fun q => (hTendstoF q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact hLimit4 ⟨_, hyA q.1 q.2⟩)
    have h0 : (UniformPowerComparison l).eval₂ (aeval liftA).toRingHom ⟨Ψ.η l, hEtaMem4 l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (UniformPowerComparison l) (aeval liftA).toRingHom A'.val.toRingHom ⟨Ψ.η l, hEtaMem4 l⟩
      rw [h1] at h
      exact h.trans (hRadius2 l))
    have h3 := Polynomial.hom_eval₂ (UniformPowerComparison l) (aeval liftA).toRingHom φ'.toRingHom ⟨Ψ.η l, hEtaMem4 l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have hIterEleven : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have hRBound2 : ∀ l, ∃ k, aeval hTendstoF ((UniformPowerComparison l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := hNonvanish3 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval Y_eq_A ((UniformPowerComparison l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((UniformPowerComparison l).coeff k) := RingHom.congr_fun hValComp2 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), AlgOfSize2 (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (hYSize2 q.1 q.2).mono (CanMatch 8 11 (by norm_num))
    have hb : Bounded2 (G^[11] m) ((UniformPowerComparison l).coeff k) := ((hComparison28 l).2 k).mono hIterEleven
    have hsz' := alg_of_size_aeval_of_bounded hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have hAtomCount2 : AlgOfSize2 (G^[12] m) EB.y ((aeval Y_eq_A ((UniformPowerComparison l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have hNonzero := hNonzeroBound _ (G^[12] m) (CanMatch 12 50 (by norm_num)) hAtomCount2 (by rw [hc]; exact hk)
    have hWitness : φ (aeval Y_eq_A ((UniformPowerComparison l).coeff k)) = algebraMap F₁ S.E (aeval hTendstoF ((UniformPowerComparison l).coeff k)) := by
      have h := RingHom.congr_fun hPhiComp3 ((UniformPowerComparison l).coeff k)
      rw [map_aeval_int (algebraMap F₁ S.E) hTendstoF]
      exact h
    rw [hWitness, h0, map_zero] at hNonzero
    exact hNonzero rfl
  obtain ⟨F', hNormEst, conicParam, hyv, hNewBound, hNested⟩ := exists_number_field_degree_height_le hT.2.2.2.2.2.2.1 F₁ hTendstoF e UniformPowerComparison hComparison28 hRBound2 hBezout2
  have hQAux2 : Q.Has2 fun l => (conicParam l : S.E) := by
    have h : (fun l => (conicParam l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, hIterMono, -⟩ := growth_closure_properties_hold G' hJ'.1
  have hGLe12 : ∀ b, G' b ≤ G'' b := fun b =>
    (hIterMono 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (hIterMono 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((CanMatch i 50 hi).trans hmLe5).trans (hGLe12 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have hFinrankLe6 : finrank F F₁ ≤ G^[8] m := hDegreeAux.trans (hsucc 7).le
  have hRankLe5 : S.r + 1 ≤ G^[11] m := hr1.trans (CanMatch 0 11 (by norm_num))
  have hgAux : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left hIterEleven _).trans (hsum 11 m _ _ le_rfl hRankLe5).2.2.1
  have hFinrank8 : finrank F F' ≤ G^[13] m :=
    hNewBound.trans ((Nat.mul_le_mul_right _ (hFinrankLe6.trans (CanMatch 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl hgAux).2.1)
  have hSevenBound2 : m ≤ G^[7] m := CanMatch 0 7 (by norm_num)
  have hIterNine : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans hSevenBound2)).1)
  have hFinrankTower2 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have hFinrankTowerF : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have hIterFinrank : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have hGrowth : finrank ℚ F₁ ≤ G^[9] m := by
      rw [hFinrankTower2]
      exact (hsum 8 m _ _ (hdm.trans (CanMatch 0 8 (by norm_num))) hFinrankLe6).2.1
    exact (hsum 9 m _ _ (CanMatch 7 9 (by norm_num)) hGrowth).1
  have hOneLeM3 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (CanMatch 1 9 (by norm_num))
  have hIterTwelve : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have base_ten_dominates_ack_ten : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ hOneLeM3 hIterNine).1
    have hPair12Aux : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ hIterFinrank (base_ten_dominates_ack_ten.trans (CanMatch 10 11 (by norm_num)))).2.1
    have hRatio11 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (hOneLeM3.trans (CanMatch 9 12 (by norm_num))) hPair12Aux).1
    have hGrowthBaseBound : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (hIterTwelve.trans (CanMatch 12 13 (by norm_num))) hRatio11).2.1
    have hGrowthSumBound : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (CanMatch 0 14 (by norm_num))) hGrowthBaseBound).2.1
    have hMulIter : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (CanMatch 0 13 (by norm_num))) le_rfl).2.1
    have hGrowthExtendedBound := (hsum 15 m _ _ (hMulIter.trans (CanMatch 14 15 (by norm_num))) hGrowthSumBound).2.1
    exact hGrowthExtendedBound.trans (hto 16 (by norm_num))
  have hHeight : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ StatementData.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, StatementData.ht (hTendstoF q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have hFOneNeZero : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, StatementData.ht (hTendstoF q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (hTendstoF q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ hFOneNeZero]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := linear_bound_of_nested_estimates hNested (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [hFinrankTowerF]; exact_mod_cast Nat.mul_le_mul_left d hFinrank8)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => hHeight _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) hExtSpec hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.size_sub_le
  refine ⟨Ψ.H, Q, F', hNormEst, conicParam, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, hasCubeInputSize - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.hHyp3]; rfl⟩, hQAux2, hPQ, hQEvalNeZero2, hFinrank8.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
