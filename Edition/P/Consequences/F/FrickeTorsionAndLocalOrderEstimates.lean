/- Reading edition
Combines torsion action matrices, Fricke function hypotheses and local vanishing order
estimates with explicit lower bounds for two thresholds depending on the prime.
-/

module
public import P.Consequences.H.HeightInvarianceViaEmbeddingProductsPart2
public import P.Consequences.R.RamificationSumOverPrimesAbovePart2
public import P.Consequences.E.ExceptionalJPrimeSumFormulasPart2
public import P.Consequences.R.RamificationWeightedSumOverAbovePrimesPart2
public import P.Consequences.F.FinitePlaceValuationToNNRealPart2
public import P.Consequences.I.InertiaAndRamificationIndexPart2
public import P.Consequences.N.NonscalarInertiaFromJOrdersAtLevel37
public import P.Consequences.I.InertiaTorsionActionOfPrimeOrderPart2
public import P.Consequences.I.IntegralJInertiaOrderFromThirtySeven
public import P.Consequences.E.ExceptionalJReductionAndPairedInertia
public import P.Consequences.P.PairedInertiaOrderBoundAtThirtySeven
public import P.Consequences.D.DiagonalApproximationNonvanishingPart2
public import P.Consequences.T.TorsionGaloisImageAndSL2Part2
public import P.Consequences.P.PrimeFieldMatrixSubgroupTrichotomyPart2
public import P.Consequences.T.TracelessMatrixCoverFromTrichotomyPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section IntegratedDimension

variable {p : ℕ} [Fact p.Prime]

private lemma exists_torsion_action_matrix {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (heBound2 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), RepresentsTorsionAction e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (heBound2 _ ?_)
    have hWitness : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, hWitness, map_zero, map_zero]
  choose f hf using hmem
  have hAdd2 : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f hAdd2
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

private lemma torsion_action_matrix_is_unit {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : RepresentsTorsionAction e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma order_p_matrix_not_scalar {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma one_or_two_ne_zero_mod_large_prime (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end IntegratedDimension

section OrderConditions

private lemma local_order_bound_mono {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : WeightedJOrderBound p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    WeightedJOrderBound p A N ρ j₁ j₂ w g' := by
  unfold WeightedJOrderBound at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma three_le_fourth_root {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma fourth_root_div_le_fourth_threshold {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ fourthRootThreshold p := by
  unfold fourthRootThreshold
  have h3 := three_le_fourth_root hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma fourth_root_div_le_sqrt_threshold {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ squareRootThreshold p := by
  unfold squareRootThreshold
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

private lemma one_lt_valuation_iff_vanishing_order_neg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ projectiveVanishingOrder v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  · rw [projectiveVanishingOrder, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma order_j_nonneg_of_sub_1728_pos {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < projectiveVanishingOrder v (j - 1728)) : 0 ≤ projectiveVanishingOrder v j := by
  by_contra hneg
  rw [not_le, ← one_lt_valuation_iff_vanishing_order_neg] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : projectiveVanishingOrder v (j - 1728) < 0 := by
    rw [← one_lt_valuation_iff_vanishing_order_neg, heq]
    exact hneg
  omega

end OrderConditions

theorem local_estimate_of_fricke_and_torsion (hAssume : PairedTorsionEvaluationData) (hProductBound27 :
    LocalToGlobalHeightEstimate) (hMatrixAlternative : MatrixSubgroupTrichotomy)
    (hTB : GeometricTorsionProductIdentity)
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits)
    (hJsubO : jRamificationOrder) (hIndexJ : latticeJEqJ) (hExistsCoeff2 : frickeFirstCoeffDifference) (hSubset2 : puiseuxRootBound)
    (hQLower : QExpansionPolynomialInJ) (hQProp : SymmetricFunctionsPolynomialInJ) (hQBound : TwoVariableQExpansionPolynomialInJ)
    (hInputs : intertwinerCompatibleMultiples) (hHeights2 : twistedCommutatorCompatibleMultiples) :
        AuxiliaryDataImpliesJPrimeSumBound := by
  intro hLift2 F _ _ W σ p M hΔ hSigma16 hpp hPowerAux6 hM1 hMp hInvariant
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, CanRouteEqualities, e, τ, hWNeZero, -, hζ, hι, hdiag, hbasis, hM4, hcyc, hlift⟩ :=
    hAssume F W W σ p hΔ hΔ hp
  obtain ⟨hTauAux13, -⟩ := hdiag rfl
  subst hWNeZero
  let P : CompatibleTorsionBasis F L (CanRouteEqualities 0) p ι ζ :=
    { e := e 0, embed_injective2 := (hbasis 0).1, torsionMemRange := (hbasis 0).2, τ := τ 0,
      lattice := hM4 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := galois_image_not_contains_SL2 hTB hΔ (by omega : 3 ≤ p) P.e P.embed_injective2 P.torsionMemRange hInvariant
  obtain ⟨m, a, J, hmLower, hJBound3, hKey6⟩ := traceless_cover_of_not_contains_sl hMatrixAlternative (by omega)
      (torsionGaloisImage P.e) hG
  have hUpdate2 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, hLambdaSpec7, -⟩ := hM4 0
    rw [hι] at hΛ
    exact scalar_of_affine_compatible_self (CanRouteEqualities 0) σ hSigma16 Λ hΛ (τ 0) hLambdaSpec7
  set S := exceptionalJPrimes M p (jInv2 (CanRouteEqualities 0)) with hS
  have hMLeP2 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have hInertia4 : ∀ w v, v ∈ S → LiesAbovePrime2 w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w g ∧
        RepresentsTorsionAction P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨hvSix, hUpperEstimate | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, hValEq⟩ := exists_inertia_action_order_eq_prime hW8 hWBound hGAuxiliary2 hWAux4 hScale hTranslate2
        hHoms hGen4 hJsubO hIndexJ hExistsCoeff2 hSubset2 hQLower hQProp hQBound hΔ hp hζ P hwv hvSix ⟨hUpperEstimate.1, by omega⟩
      exact ⟨g, X, hg, hX, order_p_matrix_not_scalar hValEq⟩
    · exact exists_nonscalar_inertia_action hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv
        hvSix hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), IsInertiaAt2 w g ∧
      RepresentsTorsionAction P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → LiesAbovePrime2 w v → ∃ k, good k w := by
    intro w v hWitness hwv
    obtain ⟨g, X, hg, hX, hns⟩ := hInertia4 w v hWitness hwv
    have hu := torsion_action_matrix_is_unit P.e P.embed_injective2 hX
    have hmem : hu.unit ∈ torsionGaloisImage P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := hKey6 hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with hGammaDef2
  have hγ : 0 ≤ γ := by positivity
  have hApplication : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, LiesAbovePrime2 w v
      then γ * relativeRamificationIndex (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (jInv2 (CanRouteEqualities 0)) + ht (jInv2 (CanRouteEqualities 0)) + log p ^ 3) := by
    intro k
    obtain ⟨hJNonneg, hJTraceZero, ha, hdet'⟩ := hJBound3 k
    obtain ⟨ψ, hPsiEq⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have hDetAux4 : ψ.det ≠ 0 := hPsiEq ▸ hdet'
    have ha0 := one_or_two_ne_zero_mod_large_prime hp ha
    have h2 := one_or_two_ne_zero_mod_large_prime (p := p) hp (Or.inr rfl)
    have hPsiTrace : ψ.trace = a k * 2 := by
      rw [hPsiEq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hJTraceZero]
      simp
    have hPsiNonscalar : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [hPsiEq] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have hScalarDiff : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [hJTraceZero, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 hScalarDiff with h | h
      · exact hJNonneg (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        IntertwinesOrScalesTracelessPart ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have hDoubleJ : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [hPsiTrace, hPsiEq]
        module
      rw [hDoubleJ, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := hLift2 p ψ.det hp hDetAux4
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← hTauAux13] at hρ
    have hRBound : R ψ (τ 0) (τ 0) ≠ 0 :=
      good_approx_ne_zero_diagonal hR ψ rfl (by rw [hPsiTrace]; exact mul_ne_zero ha0 h2) hPsiNonscalar (τ 0) hUpdate2
    have hRhoNeZero : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact hRBound hρ.symm
    have hAux5 : ∀ w, good k w → ∀ v ∈ S, LiesAbovePrime2 w v →
        WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 (CanRouteEqualities 0))) (algebraMap F L (jInv2 (CanRouteEqualities 0))) w
          (γ * relativeRamificationIndex (F := F) w) := by
      intro w hGood v hWitness hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := hGood
      have hMapCompat : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          IsInertiaAt2 w g' ∧ RepresentsTorsionAction P.e g' M₁ ∧ RepresentsTorsionAction P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ IntertwinesOrScalesTracelessPart ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨hvSix, hUpperEstimate | hell⟩ := hWitness
      · refine local_order_bound_mono (order_bound_of_traceless_inertia_relation hW8 hWBound hGAuxiliary2
          hWAux4 hScale hTranslate2 hHoms hGen4 hJsubO hIndexJ hSubset2
          hQLower hQProp hQBound hΔ hΔ hp hζ P P hR ψ rfl hDetAux4 ρ hρ hRhoNeZero hwv hvSix M hMp hUpperEstimate
              hUpperEstimate hMapCompat) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (fourth_root_div_le_sqrt_threshold hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ projectiveVanishingOrder v (jInv2 (CanRouteEqualities 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact order_j_nonneg_of_sub_1728_pos h.1
        have hspec : IsExceptionalJOrder v (jInv2 (CanRouteEqualities 0)) := Or.inr hell
        refine local_order_bound_mono (order_bound_of_intertwining_inertia hW8 hWBound hGAuxiliary2 hWAux4
            hScale hTranslate2 hHoms hGen4 hJsubO hIndexJ hSubset2
          hQLower hQProp hQBound hInputs hHeights2 hΔ hΔ hPowerAux6 hζ P P hR ψ rfl hDetAux4 ρ hρ hRhoNeZero hwv hvSix h₁ h₁
          (Or.inl hspec) hMapCompat (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (fourth_root_div_le_fourth_threshold hPowerAux6) (Nat.cast_nonneg _)
    have hPAux2 := hProductBound27 L ρ (algebraMap F L (jInv2 (CanRouteEqualities 0))) (algebraMap F L (jInv2
        (CanRouteEqualities 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, LiesAbovePrime2 w v
        then γ * relativeRamificationIndex (F := F) w else 0)
      hpp hR.pos.1 hR.pole hRhoNeZero
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨hGood, v, hWitness, hwv⟩ := hw
          exact hAux5 w hGood v hWitness hwv
        · unfold WeightedJOrderBound
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hSigmaRho⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [hSigmaRho]
        exact hsize)
    rw [height_algebra_map_eq] at hPAux2
    exact hPAux2
  have hcov := ramification_weighted_sum_bound_of_cover (L := L) S (finite_exceptional_j_primes M p _) m γ
    (2 * 10 ^ 30 * (ht (jInv2 (CanRouteEqualities 0)) + ht (jInv2 (CanRouteEqualities 0)) +
        log p ^ 3)) hγ good hcover (fun k => by convert hApplication k)
  rw [← truncated_j_prime_sum_eq_log_norm_sum] at hcov
  have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg hlog 3
  have hh : 0 ≤ ht (jInv2 (CanRouteEqualities 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast hmLower
  have hPowMono3 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [hPowMono3]
  rw [hGammaDef2] at hcov
  generalize truncatedJPrimeSum M p (jInv2 (CanRouteEqualities 0)) = Q at hcov ⊢
  generalize ht (jInv2 (CanRouteEqualities 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have hmAux2 : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have hKLeL : 0 ≤ K * l := mul_nonneg hK.le hl
  have hMulBound3 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end ArithmeticResults
