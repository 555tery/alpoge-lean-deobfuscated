/- Reading edition
Combines dual derivations, logarithmic derivative escape and algebraic size estimates to
construct bounded tuples satisfying the required Jacobian valuation inequality.
-/

module
public import P.Arithmetic.V.ValuationAdaptedLogJacobianTuples
public import P.Arithmetic.J.JacobianCoordinateSizeEstimates
public import P.Arithmetic.L.LogDerivativeMatrixTransformations
public import P.Arithmetic.A.AlgebraicLogDerivativeExtension

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7.HeightTransfer2 DeriveValuationJacobianWitness

private theorem inv_mul_inv_pow_mul_pow_eq {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem derive_valuation_jacobian_witness : DeriveValuationJacobianWitness := by
  classical
  intro dual ext pole G G' hL additionLawsExistIff alg_of_size_finite_card_le2 alg model g P T s nb e t b hP hT he ht hb hNonneg6 hDivEq2 O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set hStepAux5 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ hStepAux5 := fun i hi => iterate_mono_of_le4 hG g hi
  have hFix : G (G hStepAux5) ≤ G' g := (iterate_mono_of_le4 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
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
  obtain ⟨i₀, hi₀⟩ := hNonneg6
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have hbIntegrable : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 (hScaleBound7 l) hFix, hu0, ?_⟩
  have hNonzero : b i * P.logJacobian2 u ^ e ≠ 0 := mul_ne_zero hbIntegrable (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ hNonzero, O.valuation_le_one_iff]
  obtain ⟨O', hOAux⟩ := EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_extension_valuationSubring O
  rw [← hOAux]
  have hTB := EffectiveDerivationBounds.HasBoundedGaussianWitness.transcendenceBasis_algClosure hP
  let E : IndependentParameterField := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, hOAux]
    exact hO.1 q
  choose D hD using fun l => EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_derivation_extension_algClosure
    (EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u l)
  have hStandard : ∀ l z, AlgOfSize2 (G hStepAux5) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    log_deriv_mem_algebraic_closure alg hTB O O' hOAux hO.1 (hn.trans (hng.trans hgA))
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
  set ρ := α (b i * P.logJacobian2 (P.x ∘ T) ^ e)⁻¹ * hSplitBound ^ e with hρ
  have hRhoMembership : ρ ∈ O' := by
    set AbsoluteProjectiveHeight := b i * P.logJacobian2 (P.x ∘ T) ^ e with hkPowLeTwoH
    have hProductNeZero4 : AbsoluteProjectiveHeight ≠ 0 := mul_ne_zero hbIntegrable (pow_ne_zero _ hTransform10)
    have hBoundMem2 : hSplitBound ∈ O' := EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hIntegralBound10
    by_cases hψ : AbsoluteProjectiveHeight⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((hOAux _).2 hψ) (O'.pow_mem hBoundMem2 e)
    have hMemO9 : AbsoluteProjectiveHeight ∈ O := by
      simpa using (O.mem_or_inv_mem AbsoluteProjectiveHeight⁻¹).resolve_left hψ
    have hAlgSize6 : AlgOfSize2 hStepAux5 (P.x ∘ T) AbsoluteProjectiveHeight := by
      have h := alg_of_size_mul_inv_coord_prod_pow hG additionLawsExistIff hP he (hb i)
      rw [← log_jacobian_coords_eq_prod_inv hT] at h
      exact EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 h (lv 3 (by norm_num))
    have hEntropyBound2 : α AbsoluteProjectiveHeight ∈ R := hMemR4 AbsoluteProjectiveHeight hStepAux5 le_rfl hAlgSize6 ((hOAux _).2 hMemO9)
    have hMapAlgSize : AlgOfSize2 hStepAux5 E.y (α AbsoluteProjectiveHeight) :=
      (EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff _ _ _).2 hAlgSize6
    by_cases hint : IsIntegral R ρ
    · exact EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hint
    exfalso
    have hMulRho : α AbsoluteProjectiveHeight * ρ = hSplitBound ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hProductNeZero4, map_one, one_mul]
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
      (hMulRho ▸ hIntegralBound10.pow e) hint
    have hcont : ContainsCoords (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact hPoleOver _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact hPoleOver _ (hMemR4 _ g hng (ht j) ((hOAux _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := hDivEq2 _ hPoleRing hcont
    set a' := b i' * P.logJacobian2 u' ^ e with ha'
    have haPrime : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have hInvMem26 : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ haPrime, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have hDivBound : α (b i' / b i) ∈ O₁ := by
      refine hPoleOver _ (hMemR4 _ (G (G g)) (lv 2 (by norm_num)) (algOfSize_div2 hG additionLawsExistIff E₀ (hb i') (hb i))
        ((hOAux _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have hFAux10 : (logDerivMatrix liftF u').det ∈ O₁ := det_mem_valuationSubring O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have hLogJacobianProd : α (P.logJacobian2 (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [log_jacobian_coords_eq_prod_inv hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have hbVal : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul haPrime)
    have hJLeExp : α (P.logJacobian2 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul haPrime)
    have key : ρ = α (b i' / b i) * (logDerivMatrix liftF u').det ^ e * α a'⁻¹ := by
      rw [det_log_deriv_matrix_factorization ext hP hT liftF u', ← hDetNe6, hρ, hkPowLeTwoH, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at hLogJacobianProd ⊢
      rw [hLogJacobianProd]
      exact inv_mul_inv_pow_mul_pow_eq _ _ _ _ _ e hbVal hJLeExp
    exact hPoleData (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ hDivBound (O₁.pow_mem hFAux10 e)) hInvMem26)
  have hJPow : α (P.logJacobian2 u) ≠ 0 := (map_ne_zero _).2 hu0
  have hMapJacNe : α (P.logJacobian2 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 hTransform10
  have h₁ : (α (P.logJacobian2 u))⁻¹ = hSplitBound * X.det / α (P.logJacobian2 (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.logJacobian2 u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ hRhoMembership (O'.pow_mem hIntegral45 e)

end ArithmeticCore.Complete2.IdealSheafHeightBounds
