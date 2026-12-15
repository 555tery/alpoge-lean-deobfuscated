/- Reading edition
Shows that invertible intertwining matrices preserve power identities and nonscalarity,
then combines torsion action estimates with Fricke function and modular polynomial
hypotheses.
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
public import P.Consequences.N.NonvanishingWithoutLatticeMultipliersPart2
public import P.Consequences.T.TorsionActionMatrixIntertwinerPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section IntegratedDimension

variable {p : ℕ} [Fact p.Prime]

lemma exists_matrix_representing_torsion_action3 {F L : Type} [Field F] [Field L] [Algebra F L]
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

lemma nonscalar_of_order_eq_prime {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

lemma intertwined_pow_eq_one_iff {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

lemma not_scalar_of_intertwined {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end IntegratedDimension

section OrderConditions

lemma largePrimeDetBound_of_le {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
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

end OrderConditions

theorem fricke_estimate_of_intertwined_actions (hAssume : PairedTorsionEvaluationData) (hProductBound27 : LocalToGlobalHeightEstimate)
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits)
    (hJsubO : jRamificationOrder) (hIndexJ : latticeJEqJ) (hExistsCoeff2 : frickeFirstCoeffDifference) (hSubset2 : puiseuxRootBound)
    (hQLower : QExpansionPolynomialInJ) (hQProp : SymmetricFunctionsPolynomialInJ) (hQBound : TwoVariableQExpansionPolynomialInJ)
    (hInputs : intertwinerCompatibleMultiples) (hHeights2 : twistedCommutatorCompatibleMultiples) :
        AuxiliaryDataImpliesPairPrimeBound := by
  intro hLift2 F _ _ W₁ W₂ p M hΔ₁ hDisc hNLe hpp hPowerAux6 hM1 hMp hComparison36
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, hWNeZero, hAux6, hζ, hι, -, hbasis, hM4, hcyc, hlift⟩ :=
    hAssume F W₁ W₂ σ₀ p hΔ₁ hDisc hp
  subst hWNeZero hAux6
  let P : ∀ i, CompatibleTorsionBasis F L (W i) p ι ζ := fun i =>
    { e := e i, embed_injective2 := (hbasis i).1, torsionMemRange := (hbasis i).2, τ := τ i,
      lattice := hM4 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, hPsiNonneg, hψ⟩ := exists_torsion_action_intertwiner (L := L) hComparison36 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hLift2 p ψ.det hp hPsiNonneg
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, hLambdaLe, hTauHalf, -⟩ := hM4 0
  obtain ⟨Λ₁, hDeriv5, hτ₁, -⟩ := hM4 1
  rw [hι] at hLambdaLe hDeriv5
  have hRBound : R ψ (τ 0) (τ 1) ≠ 0 := good_approx_ne_zero_of_no_compat hR ψ rfl (τ 0) (τ 1)
    (not_affine_compatible_of_zero_mult (W 0) (W 1) σ₀ hNLe Λ₀ Λ₁ hLambdaLe hDeriv5 (τ 0) (τ 1) hTauHalf hτ₁)
  have hRhoNeZero : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact hRBound hρ.symm
  have hMapEq2 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, RepresentsTorsionAction (P i).e σ X := fun i σ =>
    exists_matrix_representing_torsion_action3 (e i) (hbasis i).1 (hbasis i).2 σ
  have hMLeP3 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have hAux5 : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ exceptionalJPairPrimes M p (jInv2 (W 0)) (jInv2 (W 1)),
      LiesAbovePrime2 w v → WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 (W 0)))
        (algebraMap F L (jInv2 (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * relativeRamificationIndex (F := F) w) := by
    intro w v hWitness hwv
    obtain ⟨hvSix, hValBound6, hValBoundTwo, hspec⟩ := hWitness
    rcases lt_or_ge (projectiveVanishingOrder v (jInv2 (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (projectiveVanishingOrder v (jInv2 (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, hValEq⟩ := exists_inertia_action_order_eq_prime hW8 hWBound hGAuxiliary2 hWAux4 hScale hTranslate2
        hHoms hGen4 hJsubO hIndexJ hExistsCoeff2 hSubset2 hQLower hQProp hQBound hΔ₁ hp hζ (P 0) hwv hvSix ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := hMapEq2 1 σ
      refine largePrimeDetBound_of_le (order_bound_of_traceless_inertia_relation hW8 hWBound hGAuxiliary2
          hWAux4 hScale hTranslate2 hHoms hGen4 hJsubO hIndexJ hSubset2
        hQLower hQProp hQBound hΔ₁ hDisc hp hζ (P 0) (P 1) hR ψ rfl hPsiNonneg ρ hρ hRhoNeZero hwv hvSix M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, nonscalar_of_order_eq_prime hValEq,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (fourth_root_div_le_sqrt_threshold hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, hValEq⟩ := exists_inertia_action_order_eq_prime hW8 hWBound hGAuxiliary2 hWAux4 hScale hTranslate2
        hHoms hGen4 hJsubO hIndexJ hExistsCoeff2 hSubset2 hQLower hQProp hQBound hΔ₁ hp hζ (P 0) hwv hvSix ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := hMapEq2 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (intertwined_pow_eq_one_iff hPsiNonneg
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans hValEq) (inertia_order_ne_prime_of_j_integral hW8 hWBound hWAux4 hScale hTranslate2 hHoms
        hGen4 hIndexJ hDisc hp hζ (P 1) hwv hvSix h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, hValEq⟩ := exists_inertia_action_order_eq_prime hW8 hWBound hGAuxiliary2 hWAux4 hScale hTranslate2
        hHoms hGen4 hJsubO hIndexJ hExistsCoeff2 hSubset2 hQLower hQProp hQBound hDisc hp hζ (P 1) hwv hvSix ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := hMapEq2 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (intertwined_pow_eq_one_iff hPsiNonneg
        (hψ σ X₁ X₂ hX₁ hX₂))).trans hValEq) (inertia_order_ne_prime_of_j_integral hW8 hWBound hWAux4 hScale hTranslate2 hHoms
        hGen4 hIndexJ hΔ₁ hp hζ (P 0) hwv hvSix h₁ σ X₁ hσ hX₁)
    · have hMapCompat : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt2 w σ ∧
          RepresentsTorsionAction (P 0).e σ X₁ ∧ RepresentsTorsionAction (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ IntertwinesOrScalesTracelessPart ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := exists_nonscalar_inertia_action hW8 hWBound hWAux4 hScale hTranslate2
            hHoms hGen4 hIndexJ hΔ₁ hp hζ (P 0) hwv hvSix hell
          obtain ⟨X₂, hX₂⟩ := hMapEq2 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := exists_nonscalar_inertia_action hW8 hWBound hWAux4 hScale hTranslate2
            hHoms hGen4 hIndexJ hDisc hp hζ (P 1) hwv hvSix hell
          obtain ⟨X₁, hX₁⟩ := hMapEq2 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            not_scalar_of_intertwined hPsiNonneg (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine largePrimeDetBound_of_le (order_bound_of_intertwining_inertia hW8 hWBound hGAuxiliary2 hWAux4
          hScale hTranslate2 hHoms hGen4 hJsubO hIndexJ hSubset2
        hQLower hQProp hQBound hInputs hHeights2 hΔ₁ hDisc hPowerAux6 hζ (P 0)
            (P 1) hR ψ rfl hPsiNonneg ρ hρ hRhoNeZero hwv hvSix h₁ h₂ hspec
        hMapCompat (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (fourth_root_div_le_fourth_threshold hPowerAux6) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have hPAux2 := hProductBound27 L ρ (algebraMap F L (jInv2 (W 0))) (algebraMap F L (jInv2 (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ exceptionalJPairPrimes M p (jInv2 (W 0)) (jInv2 (W 1)), LiesAbovePrime2 w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * relativeRamificationIndex (F := F) w else 0)
    hpp hR.pos.1 hR.pole hRhoNeZero
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, hWitness, hwv⟩ := hw
        exact hAux5 w v hWitness hwv
      · unfold WeightedJOrderBound
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hSigmaRho⟩ := hconj σ
      rw [hSigmaRho, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [height_algebra_map_eq, height_algebra_map_eq] at hPAux2
  have hcov := ramification_weighted_sum_bound_of_cover (L := L) (exceptionalJPairPrimes M p (jInv2 (W 0)) (jInv2 (W 1)))
    (finite_exceptional_j_pair_primes M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (jInv2 (W 0)) + ht (jInv2 (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert hPAux2)
  rw [← pair_prime_sum_eq_log_norm_sum, Nat.cast_one, one_mul] at hcov
  have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (jInv2 (W 0)) + ht (jInv2 (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (jInv2 (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (jInv2 (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg hlog 3
    linarith
  have hPowMono3 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [hPowMono3]
  generalize truncatedPairJPrimeSum M p (jInv2 (W 0)) (jInv2 (W 1)) = Q at hcov ⊢
  generalize ht (jInv2 (W 0)) + ht (jInv2 (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end ArithmeticResults
