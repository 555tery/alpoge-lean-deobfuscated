/- Reading edition
Shows that nonzero natural scaling preserves Bézout identities against Xʲ − 1 and controls
polynomial size, then combines auxiliary estimates for the main bound.
-/

module
public import P.Consequences.G.GaloisDisplacementInSubgroup
public import P.Consequences.G.GenericPointLocusMembership
public import P.Consequences.S.StabilizerMembershipOfTranslates
public import P.Consequences.E.ExceptionalElementDegreeBounds
public import P.Consequences.T.TorsionDifferenceReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

namespace ArithmeticDifferencePolyStatement

theorem bezout_x_pow_sub_one_nsmul {Φ : Polynomial ℤ} (h : coprimeToCyclotomic Φ) {c : ℕ} (hc : c ≠ 0) :
    coprimeToCyclotomic (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem polynomial_size_nsmul {Φ : Polynomial ℤ} {e e' c : ℕ} (h : BoundedIntPolynomial e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    BoundedIntPolynomial e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end ArithmeticDifferencePolyStatement

theorem scaled_relation_bound_of_estimates : ArithmeticDifferencePolyStatement := by
  intro hRG hPairNondeg hMainApp G G' hIndexJ hT hFBound hTS hGinW hPBound2 hRpowLe hSpanAux2 S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F hFinDim3
      hDegLt
  classical
  have hG : Good G := hIndexJ.1
  have hL : Lift G G' := hIndexJ.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.DataAndLawsOfSize g θ := hA.1
  obtain ⟨V₁, hV₁, hResLeft2⟩ := hGinW S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.size_sub_le
  obtain ⟨optionIdx, e, he, hMulNeZero⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, hVTwoSpec, hfe, hf⟩ := hSpanAux2 S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.hHyp3 optionIdx e he hMulNeZero
  set matrixBlock_conj := G g + G g with hDoubleGEq
  obtain ⟨p, O, hp, hgp, hProj5, hvAux6, hMemIff10, hPl⟩ := hPBound2 matrixBlock_conj S.k S.E (V₁ ∪ V₂) (hV₁.union2 hV₂)
  have hGood : S.IntegralGroupLaw O := hResLeft2 O fun t ht => hMemIff10 t (Finset.mem_union_left _ ht)
  have hVTwoMemO : ∀ t ∈ V₂, t ∈ O := fun t ht => hMemIff10 t (Finset.mem_union_right _ ht)
  set g₃ := G matrixBlock_conj ^ 2 with hgThreeDef
  have hgLeThree2 : g ≤ g₃ := by
    have h1 := hG.lowerTail g
    have h2 := hG.lowerTail matrixBlock_conj
    have h3 : G matrixBlock_conj ≤ G matrixBlock_conj ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have hpSqLe : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left hProj5 2
  obtain ⟨V₃, hV₃, hVThreeSpec⟩ := hTS S g₃ θ (hA.mono hgLeThree2)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with hVDef
  set hRangeStable := g + matrixBlock_conj + G g₃ with hTotalBoundEq
  have hV : BoundedExceptionalSet hRangeStable V := (Ψ.constants.1.union2 (hV₁.union2 hV₂)).union2 hV₃
  obtain ⟨hAdjoinFinite2, hDiffWeight⟩ := ArithmeticDifferencePolyStatement.adjoin_finrank_le_pow (k := S.k) hV
  have := hFinDim3
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨hSupFinite, hSupFinrankLe⟩ := ArithmeticDifferencePolyStatement.sup_finrank_le_mul F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, hSigmaMem5, q, hTwoLe7, hqp, hSigmaMap⟩, hCount⟩ := hPl F₁ hSupFinite
  set d := finrank ℚ S.k * finrank S.k F₁ with hdDef2
  obtain ⟨Φ₀, hPhiZeroMem2, hPhiZeroBound, hPhiProp2⟩ := hFBound S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O hGood q σ hTwoLe7
    (hqp.trans (Nat.le_add_left _ _)) hSigmaMap
  have hFixingSubgroupLe : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have hFixV : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have hFixPsiV : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    hFixV τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.RationalPoint2 S.E, p ^ 2 • u = 0 → S.act2 τ u = u := by
    intro τ hτ u hu
    refine kernelFrobeniusAssembly.arithmetic_action_eq_of_fixing S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (hVThreeSpec (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) hpSqLe hu hy hc l))))
  set A : Set (S.G.RationalPoint2 S.E) := {z | ∃ w, z.Has2 w ∧ ImportedGeneralCase (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.act2 τ (m • z) = m • z} with hADef
  have hActionMem3 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.act2 τ z ∈ A := by
    rintro τ hτ hResidue6 z ⟨w, hw, hgen, m, hm, hZBound⟩
    obtain ⟨h1, h2⟩ := ArithmeticDifferencePolyStatement.automorph_preserves_generic S Ψ.sized (fun x =>
        (Ψ.has_finite_field_model τ hResidue6 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, hZBound τ hτ]
    exact hZBound τ' hτ'
  have hDiffTorsion : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.act2 τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, hZBound⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, hZBound τ hτ, sub_self]⟩
  have hComp2 : G^[6] (G g₃) ≤ G' g := by
    have h1 : matrixBlock_conj ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.growth_le_step (hG.twice_pow_le (i := 3) (hG.growth_le_step h1)
      ((hG.thousand_le_iterate g).trans' (by norm_num) |>.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)))
    exact hL.le (hG.iterate_mono_step 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.RationalPoint2 S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', hGenAux2, -⟩ u hpu hxu
    have hSizeBound38 := ArithmeticDifferencePolyStatement.mem_locus_of_generic S Ψ.sized hw' hGenAux2
    have hloc : x + u ∈ S.specialisations P := by
      have h := (S.mem_stabilizer_iff2 P _).1 (Ψ.le (neg_mem hxu)) x' hSizeBound38
      convert h using 1
      abel
    obtain ⟨scaleK, -, hbSq⟩ := (importedLogForms.RationalPoint2.has_rep u).has_open_chart
    have hc := (importedLogForms.RationalPoint2.has_rep u).smul (inv_ne_zero hbSq)
    have hcb : ((u.1.rep scaleK)⁻¹ • u.1.rep) scaleK = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hbSq]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans hpSqLe
    have hVAux4 := hVThreeSpec p u _ scaleK hp.ne_zero hpg hpu hc hcb
    have hstab := ArithmeticDifferencePolyStatement.mem_stabilizer_of_translate_mem_locus S hG hT hRpowLe hS
      (hgLeThree2.trans (hG.lowerTail g₃).le) Ψ.sized hw (hgen.mono hComp2) hc (fun l => hV₃.2 _ (hVAux4 l)) hloc
    obtain ⟨hnNonneg, hIndexPos3, hIndexBound16⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.lowerTail g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hnNonneg (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (hIndexBound16 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ isFrobeniusLift O 1 τ} with hI3
  have hBounds2 : ∀ τ ∈ I, ∀ z ∈ A, S.act2 τ z - z ∈ Ψ.H := by
    rintro τ ⟨hTauMem13, hInertia10⟩
    exact ArithmeticDifferencePolyStatement.galois_displacement_mem_subgroup S hRG hPairNondeg hMainApp hΛ hGood hp hvAux6
        Ψ.exists_semiabelian_pow_eq hInertia10
      (fun b => (Ψ.has_finite_field_model τ (hFixPsiV τ hTauMem13) b).2) (hp2 τ hTauMem13) (hActionMem3 τ (hFixingSubgroupLe hTauMem13) (hFixPsiV τ hTauMem13))
      (hDiffTorsion τ (hFixingSubgroupLe hTauMem13)) hsep
  have hLevelSet : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          isFrobeniusLift O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ hInertia10 => ha τ ⟨hτ, hInertia10⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have hFew : finiteValueGroupSegment O p I := by
    unfold finiteValueGroupSegment
    rw [hLevelSet]
    exact Set.finite_of_encard_le_coe hCount
  have hKUpper : hFew.toFinset.card ≤ d + 1 :=
    ArithmeticDifferencePolyStatement.card_toFinset_le_of_encard_le hFew (by rw [hLevelSet]; exact hCount)
  have hMemWitt : ∀ l, e l ∈ O := fun l => hVTwoMemO _ (hVTwoSpec l).1
  let C : ReductionTorsionBoundReduction.GaussianRayAgreement S O :=
    { o := optionIdx, e, inChart := he, zeroEval := hMulNeZero, integral := hMemWitt, add :=
        (hPairNondeg S O hGood).1 optionIdx e he hMulNeZero hMemWitt }
  let R : ReductionTorsionBoundReduction.PolynomialRetraction S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => hVTwoMemO _ ((hVTwoSpec l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.lowerTail g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    kernelFrobeniusAssembly.valuation_natCast_eq_one_of_not_dvd O hp hvAux6 (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have hVTwoSubset : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => hFixV τ hτ _ (hVTwoSubset _ ((hVTwoSpec l).2 m)), fun l => hFixV τ hτ _ (hVTwoSubset _
        (hVTwoSpec l).1)⟩
  have hFinrankFOne : finrank S.k F₁ ≤ g * hRangeStable ^ hRangeStable := hSupFinrankLe.trans (Nat.mul_le_mul hDegLt hDiffWeight)
  have hdBound2 : d ≤ g * (g * hRangeStable ^ hRangeStable) :=
    Nat.mul_le_mul (ArithmeticDifferencePolyStatement.finrank_rat_le_of_bounded hS) hFinrankFOne
  have b1 : matrixBlock_conj ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl le_rfl
  have b2 : G matrixBlock_conj ≤ G^[3] g := hG.growth_le_step b1
  have first_index_card_le_two_pow_T : g₃ ≤ G^[4] g := hG.twice_pow_le (i := 3) b2
    ((hG.thousand_le_iterate g).trans' (by norm_num) |>.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  have first_construction_cost_le_size : G g₃ ≤ G^[5] g := hG.growth_le_step first_index_card_le_two_pow_T
  have first_size_le_two_pow_T : g + matrixBlock_conj ≤ G^[5] g := hG.up (hG.val_add_le (i := 2) (hG.le_growth_iterate 2 g) b1) (by norm_num)
  have hFirstBound : hRangeStable ≤ G^[6] g := hG.val_add_le first_size_le_two_pow_T first_construction_cost_le_size
  have hSecondBound : hRangeStable ^ hRangeStable ≤ G^[7] g := hG.twice_pow_le hFirstBound hFirstBound
  have hBBound3 : g * hRangeStable ^ hRangeStable ≤ G^[8] g := hG.val_prod_le_add (hG.up (hG.le_growth_iterate 7 g) le_rfl) hSecondBound
  have hCw : d ≤ G^[9] g := hdBound2.trans (hG.val_prod_le_add (hG.le_growth_iterate 8 g) hBBound3)
  have hPowLeIterate : p ^ d ≤ G^[10] g := hG.twice_pow_le (hG.up (hProj5.trans b2) (by norm_num)) hCw
  have hPowLe34 : G (g + p ^ d) ≤ G^[12] g := hG.growth_le_step (hG.val_add_le (hG.le_growth_iterate 10 g) hPowLeIterate)
  have ad_mulVec_eq_zero : p ^ hFew.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.add_le_iterate 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos hKUpper).trans
      (hG.twice_pow_le (i := 10) (hG.up (hProj5.trans b2) (by norm_num)) (hG.val_add_le hCw h1))
  have topRightBlock : n * p ^ hFew.toFinset.card ≤ G^[12] g :=
    hG.val_prod_le_add (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up ad_mulVec_eq_zero (by norm_num))
  refine ⟨V, σ, (R.n * p ^ hFew.toFinset.card) • Φ₀, hV.mono (hL.le hFirstBound (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), hFixingSubgroupLe hSigmaMem5, hFixV σ hSigmaMem5, ?_,
        ?_, ?_⟩
  · exact ArithmeticDifferencePolyStatement.bezout_x_pow_sub_one_nsmul hPhiZeroMem2 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact ArithmeticDifferencePolyStatement.polynomial_size_nsmul hPhiZeroBound (hL.le hPowLe34 (by norm_num)) (hL.le
      (hG.val_prod_le_add topRightBlock hPowLe34) (by norm_num))
  · intro x w m hxw hgen hm hfix τ hTauFix hResidue6
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have hTauFixPsiV : ∀ t ∈ Ψ.V, τ t = t := fun t ht => hResidue6 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact ArithmeticDifferencePolyStatement.torsion_diff_poly_mem_subgroup S hRG hPairNondeg hGood hp hvAux6 R rfl hunit I hI hFew σ Φ₀
        hPhiProp2
      (hActionMem3 σ (hFixingSubgroupLe hSigmaMem5) (hFixPsiV σ hSigmaMem5)) hBounds2 hx (hActionMem3 τ hTauFix hTauFixPsiV x hx) (hDiffTorsion τ hTauFix x hx)

end ArithmeticResults.LogCotangent2
