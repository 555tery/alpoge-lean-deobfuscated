/- Reading edition
Uses dual derivations, algebraic size estimates and a transcendence basis model to
construct bounded coordinates whose logarithmic Jacobian satisfies the required valuation
inequality.
-/

import P.GeometricBounds.C.CoordinatePairFromGeodesicProfile
import P.Arithmetic.V.ValuationJacobianWitnessConstruction

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness

theorem exists_bounded_log_jacobian_witness (dual : LogJacobianBounds.DualDerivationsExist2) (ext : LogJacobianBounds.DerivationBasisExtensionality)
    (pole : Complete2.IdealSheafHeightBounds.DivisorialPoleValuationExists) {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (alg_of_size_finite_card_le2 : BoundedAlgebraicElementCount G)
    (alg : HeightTransfer2.AlgebraicDerivativeGrowthBound G) (model : EffectiveDerivationBounds.TranscendenceBasisModel G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) (he : e ≤ g) {f b : P.K}
    (hb : AlgOfSize2 g (P.x ∘ T) b) (hbIntegrable : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | AlgOfSize2 g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (hDivEq2 : ∀ O₁, IsDivisorial2 P.n O₁ → (∀ a ∈ O, AlgOfSize2 g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.logJacobian2 u) ^ e) :
    ∃ u, (∀ l, AlgOfSize2 (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.logJacobian2 u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set hStepAux5 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ hStepAux5 := fun i hi => iterate_mono_of_le4 hG g hi
  have hgA : hStepAux5 ≤ G hStepAux5 := (hG.lowerTail _).le
  obtain ⟨hn, hM⟩ := pairBounded_n_le_and_M_lt hP
  have hng : g ≤ hStepAux5 := lv 0 (by norm_num)
  set E₀ := coordinateSizeData P T hP.2.1
  have hCardLe10 : Fintype.card E₀.τ ≤ G (G hStepAux5) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.lowerTail _).le))
  obtain ⟨hSFinite, -⟩ := alg_of_size_finite_card_le2 E₀ (G (G hStepAux5)) hCardLe10
  have hCoord : ∀ c, AlgOfSize2 hStepAux5 (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize2 hStepAux5 (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (alg_of_size_coord_and_inv additionLawsExistIff hP c).1 (lv 1 (by norm_num)),
      EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (alg_of_size_coord_and_inv additionLawsExistIff hP c).2 (lv 2 (by norm_num))⟩
  have hScaledLe2 : ∀ c, P.x (T c) ∈ {a : P.K | AlgOfSize2 (G (G hStepAux5)) (P.x ∘ T) a} := fun c =>
    EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hCoord c).1 (hgA.trans (hG.lowerTail _).le)
  have hTransform10 : P.logJacobian2 (P.x ∘ T) ≠ 0 := by
    rw [log_jacobian_coords_eq_prod_inv hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, hScaleBound7, hu0, hCramer4⟩ := exists_valuation_adapted_tuple P O hSFinite hScaledLe2 hTransform10
  refine ⟨u, hScaleBound7, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', hOAux⟩ := EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_extension_valuationSubring O
  rw [← hOAux]
  have hTB := EffectiveDerivationBounds.HasBoundedGaussianWitness.transcendenceBasis_algClosure hP
  let E : IndependentParameterField := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, hOAux]
    exact hO q
  choose D hD using fun l => EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_derivation_extension_algClosure
    (EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u l)
  have hStandard : ∀ l z, AlgOfSize2 (G hStepAux5) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    log_deriv_mem_algebraic_closure alg hTB O O' hOAux hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => hCramer4 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, hXiSize, hRData, hIndepAux, hMemR2, hEigenMemR⟩ :=
    model E O' hStepAux5 hQ' hTB (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have hCardIota : Fintype.card ι = Fintype.card (Fin P.n) := card_eq_of_isTranscendenceBasis hξ hTB
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq hCardIota).symm
  obtain ⟨F, hFEval2, hFSum⟩ := exists_dual_log_deriv_expansion dual ext ξ hξ
  have hRF : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), AlgOfSize2 hStepAux5 E.y z → IsIntegral R (F j z / z) := fun j =>
    hEigenMemR (F j) fun k => ⟨if j = k then 1 else 0, by rw [hFEval2]; split_ifs <;> simp⟩
  have hMemR4 : ∀ (a : P.K) (m : ℕ), m ≤ hStepAux5 → AlgOfSize2 m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => hMemR2 _ trivial
      ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 (EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 ha hm)) hmem
  let liftF : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let xiFin : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have hDSum : ∀ l z, D l z = ∑ k, D l (xiFin k) / xiFin k * liftF k z := fun l z => by
    rw [hFSum (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := logDerivMatrix (K := AlgebraicClosure P.K) D xiFin with hX
  have hIntegral45 : X.det ∈ O' := det_mem_valuationSubring O' X fun k l => by
    simpa [hX, logDerivMatrix] using hStandard l (xiFin k) (hXiSize (eqv k))
  set hSplitBound := (logDerivMatrix liftF (P.x ∘ T)).det with hDetNe6
  have hIntegralBound10 : IsIntegral R hSplitBound := isIntegral_det R _ fun c j =>
    (hRF (eqv j)).2 _ trivial ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 (hCoord c).1)
  have hrel : α (P.logJacobian2 (P.x ∘ T) / P.logJacobian2 u) = hSplitBound * X.det := by
    rw [← det_dual_log_deriv_eq_jacobian_ratio u hu0 D hD, log_deriv_matrix_change_of_basis liftF D xiFin hDSum, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => hMemR4 a g hng ha.1 ((hOAux _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have hMapJacNe : α (P.logJacobian2 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 hTransform10
  have hb' : α b ≠ 0 := (map_ne_zero _).2 hbIntegrable
  set ρ := α (f * b) * α (b * P.logJacobian2 (P.x ∘ T) ^ e)⁻¹ * hSplitBound ^ e with hρ
  have hRhoMembership : ρ ∈ O' := by
    set AbsoluteProjectiveHeight := b * P.logJacobian2 (P.x ∘ T) ^ e with hkPowLeTwoH
    have hProductNeZero4 : AbsoluteProjectiveHeight ≠ 0 := mul_ne_zero hbIntegrable (pow_ne_zero _ hTransform10)
    have hBoundMem2 : hSplitBound ∈ O' := EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hIntegralBound10
    by_cases hψ : AbsoluteProjectiveHeight⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (hIndepAux _ hcR) ((hOAux _).2 hψ)) (O'.pow_mem hBoundMem2 e)
    have hMemO9 : AbsoluteProjectiveHeight ∈ O := by
      simpa using (O.mem_or_inv_mem AbsoluteProjectiveHeight⁻¹).resolve_left hψ
    have hAlgSize6 : AlgOfSize2 hStepAux5 (P.x ∘ T) AbsoluteProjectiveHeight := by
      have h := alg_of_size_mul_inv_coord_prod_pow hG additionLawsExistIff hP he hb
      rw [← log_jacobian_coords_eq_prod_inv hT] at h
      exact EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 h (lv 3 (by norm_num))
    have hEntropyBound2 : α AbsoluteProjectiveHeight ∈ R := hMemR4 AbsoluteProjectiveHeight hStepAux5 le_rfl hAlgSize6 ((hOAux _).2 hMemO9)
    have hMapAlgSize : AlgOfSize2 hStepAux5 E.y (α AbsoluteProjectiveHeight) := (EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 hAlgSize6
    by_cases hint : IsIntegral R ρ
    · exact EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hint
    exfalso
    have hMulRho : α AbsoluteProjectiveHeight * ρ = α (f * b) * hSplitBound ^ e := by
      have : α AbsoluteProjectiveHeight ≠ 0 := (map_ne_zero _).2 hProductNeZero4
      rw [hρ, map_inv₀]
      field_simp
    have hAlgebra : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      is_algebraic_of_basis_or_inv_mem hTB R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (hMemR4 _ hStepAux5 le_rfl (hCoord c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (hMemR4 _ hStepAux5 le_rfl (hCoord c).2 h)
    obtain ⟨O₁, hPoleRing, hPoleOver, hPoleData, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α AbsoluteProjectiveHeight) ρ (transcendence_basis_of_pair_bounded hP) (fg_top_intermediateField P) inferInstance hAlgebra hRData
      (fun j => (hRF j).1) hEntropyBound2 ((map_ne_zero _).2 hProductNeZero4) (fun j => (hRF j).2 _ trivial hMapAlgSize)
      (hMulRho ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (hIntegralBound10.pow e)) hint
    obtain ⟨u', hu'⟩ := hDivEq2 _ hPoleRing fun a ha h => hPoleOver _ (hMemR4 a g hng h ((hOAux _).2 ha))
    have hJNonneg : P.logJacobian2 u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hJNonneg)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have hFAux10 : (logDerivMatrix liftF u').det ∈ O₁ := det_mem_valuationSubring O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have hLogJacobianProd : ∏ c, α (P.x (T c)) = (α (P.logJacobian2 (P.x ∘ T)))⁻¹ := by
      rw [log_jacobian_coords_eq_prod_inv hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have hJLeExp : α (P.logJacobian2 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 hJNonneg
    have key : ρ = α (f / P.logJacobian2 u' ^ e) * (logDerivMatrix liftF u').det ^ e := by
      rw [det_log_deriv_matrix_factorization ext hP hT liftF u', ← hDetNe6, hρ, hkPowLeTwoH, ← hα, hLogJacobianProd]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact hPoleData (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem hFAux10 e))
  have hJPow : α (P.logJacobian2 u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.logJacobian2 u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ hRhoMembership (O'.pow_mem hIntegral45 e)

theorem derive_bounded_divisorial_witness : DivisorialWitnessFromDerivations := by
  intro dual ext pole G G' hL additionLawsExistIff alg_of_size_finite_card_le2 alg model s d m N X e hy he hm f hfe hlog O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.le_growth_iterate 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.pair_bounded_of_graded_family (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (pairBounded_n_le_and_M_lt hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [DifferentialFieldPresentation.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have hExpLe8 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : IndependentParameterField := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := exists_bounded_log_jacobian_witness dual ext pole hG additionLawsExistIff alg_of_size_finite_card_le2 alg model hP (X.to_pair_dual_to_coordinates _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.succ_comp_index_eq_basis] using
      EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (algOfSize_inv additionLawsExistIff E (he.2 i)) (hG.lowerTail _).le)
    (inv_ne_zero hExpLe8) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.succ_comp_index_eq_basis] using algOfSize_div2 hG additionLawsExistIff E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.to_pair_log_jacobian_eq2, DifferentialFieldPresentation.Le] using hlog O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.to_pair_log_jacobian_eq2, DifferentialFieldPresentation.Le] using hle⟩
  simpa only [X.succ_comp_index_eq_basis] using EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
