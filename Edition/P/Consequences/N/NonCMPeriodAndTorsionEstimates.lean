/- Reading edition
Excludes j-values 0 and 1728 when lattice endomorphisms are integral scalars, and combines
torsion evaluations, subgroup trichotomy and local-to-global height estimates.
-/

module
public import P.Consequences.F.FrobeniusMatrixGenericJVariant
public import P.Consequences.H.HeightBoundOrAuxiliaryPrimeIdealPart2
public import P.Consequences.H.HeightAfterSubtracting1728Part3
public import P.Consequences.G.GaloisPrimeNormHeightEstimate
public import P.Consequences.F.FrobeniusConjugatesAndPrimeWeightsPart2
public import P.Consequences.G.GaloisImageFromFullTorsionActionPart2
public import P.AdditionalResults.E.ExposedFiveModuleReexportsPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
public import P.Consequences.I.IntegralMultipliersOfNormalizedLatticesPart3
public import P.Consequences.S.SpecialJLatticeEndomorphismsPart2
public import P.Consequences.G.GaloisRepresentationOnTorsionPart3
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_height_one_prime_above {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma j_ne_special_of_lattice_end_int (hT : KroneckerFrickeInputs) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : IsCompatiblePeriodPair (W.map σ) Λ) (τ : ℍ) (hLambdaSpec7 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hLatticeEndomorphism : ∀ α : ℂ, (∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) → ∃ n : ℤ, α = n) :
    jInv2 W ≠ 0 ∧ jInv2 W ≠ 1728 := by
  have hMapDeltaNe : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have hIndexJ := jFunction_eq_jInvariant_of_ratio hT.latticeJ _ hMapDeltaNe Λ hΛ τ hLambdaSpec7
  have hMapEq12 : jInv2 (W.map σ) = σ (jInv2 W) := by
    simp only [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have hPair2 : modularJ τ = 0 ∨ modularJ τ = 1728 := by
    rw [hIndexJ, hMapEq12]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, hNormPos8⟩ := exists_noninteger_lattice_multiplier hT.hReduction7 hT.latticeJ τ hPair2
  obtain ⟨n, hn⟩ := hLatticeEndomorphism α hα
  exact hNormPos8 n hn

theorem torsion_reduction_of_subgroup_trichotomy (hT : KroneckerFrickeInputs) (hPAux : PairedTorsionEvaluationData) (hPAux2 : LocalToGlobalHeightEstimate)
    (hG3 : SmallSplitPrimeOutsideSet) (hD : MatrixSubgroupTrichotomy) (hTB : GeometricTorsionProductIdentity)
    (hL : LiftStatement) : ExceptionalPrimeFourthRootBound := by
  intro F _ _ W σ p hΔ hcSpec2 hp hPowLe
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (jInv2 W) := ht_nonneg _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have hNatAbsLe : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hNatAbsLe]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact quarter_power_bound_of_lt_thousand _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, hWNeZero, hAux6, -, hEmbeddingComp, hAgreement, he, hτ, -, hlift⟩ :=
    hPAux F W W σ p hΔ hΔ hp1
  obtain ⟨hAgreementAux, hProdAux5⟩ := hAgreement rfl
  subst hEmbeddingComp
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [hWNeZero, hAux6]
  have hDeltaMap2 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, hLambdaSpec7, -⟩ := hτ 0
  rw [hWNeZero] at hΛ
  have hLatticeEndomorphism : ∀ α : ℂ, (∀ ω ∈ (periodPairOf (τ 0)).lattice, α * ω ∈ (periodPairOf (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => normalized_lattice_multiplier_is_int hcSpec2 Λ hΛ (τ 0) hLambdaSpec7 α hα
  have hj := j_ne_special_of_lattice_end_int hT hΔ _ Λ hΛ (τ 0) hLambdaSpec7 hLatticeEndomorphism
  have hx : ∀ k, (![jInv2 W, jInv2 W - 1728, jInv2 W, jInv2 W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![jInv2 W, jInv2 W - 1728, jInv2 W, jInv2 W - 1728] : Fin 4 → F) k) ≤
      4 * ht (jInv2 W) + 4 * Real.log 3456 := by
    have h1 := height_sub_1728_le (jInv2 W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases fourth_root_bound_or_aux_prime hG3 _ hx (ht (jInv2 W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, hLogBound10, hLogHeight2, hMuAux2, hLogBound9, hq, hqPos2⟩
  · rwa [hNatAbsLe] at hfin
  rw [hNatAbsLe] at hMuAux2
  have hJZero : projectiveVanishingOrder q (jInv2 W) = 0 := by simpa using hqPos2 0
  have hJ1728 : projectiveVanishingOrder q (jInv2 W - 1728) = 0 := by simpa using hqPos2 1
  have hJInv : ∀ i, (jInv2 (W' i) = 0 ∧ l % 3 = 1) ∨ (jInv2 (W' i) = 1728 ∧ l % 4 = 1) ∨
      (jInv2 (W' i) ≠ 0 ∧ jInv2 (W' i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W' i)) = 0 ∧
        projectiveVanishingOrder q (jInv2 (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, hJZero, hJ1728⟩)
  choose residueMap hRhoAux5 using fun i => exists_galois_rep_of_torsion_basis (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := exists_height_one_prime_above (L := L) q
  obtain ⟨σ₀, hSigmaZero⟩ := exists_frobenius_at_of_prime_norm q l hl hq w₀ hw₀
  have hr₀ := frobenius_matrix_generic_j hT ι p hp1 (W' 0) (hDeltaMap2 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    hLogBound10 hLogHeight2 hLogBound9 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, hJZero, hJ1728⟩) w₀ hw₀ σ₀ hSigmaZero _ (hRhoAux5 0 σ₀)
  have hG := galois_image_contains_sl_of_torsion hTB (W' 0) (hDeltaMap2 0) p (by omega) (e 0) (he 0)
    (residueMap 0) (hRhoAux5 0) (by rw [hW' 0]; exact hPowLe)
  obtain ⟨a, J, H, hJNonneg, hJTraceZero, ha, hDetAux4, -, hIdealSpec4, hH⟩ :=
    exists_traceless_twisted_commutant hD (by omega) (residueMap 0).range hG (residueMap 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 hDetAux4
  obtain ⟨ρ, hRhoLift, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have hRhoPos : ρ ≠ 0 := by
    intro h0
    apply ModularExpansionData.eval_ne_zero_of_no_complex_mult hR (by omega) ha0 hJTraceZero hJNonneg rfl hLatticeEndomorphism
    have h := hRhoLift
    rw [← hAgreementAux, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (residueMap 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact hIdealSpec4
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((residueMap 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((residueMap 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (residueMap 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have hPowProd := degree_le_index_mul_frobenius_sum q l hl hq w₀ hw₀ σ₀ hSigmaZero (H.comap (residueMap 0)) 60 hidx P hP
  have hAux5 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', IsFrobeniusAt2 l w σ' ∧ P σ'},
      WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 W)) (algebraMap F L (jInv2 W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := frobenius_matrices_pair hT ι p hp1 W' hDeltaMap2 e he τ hτ hR (a • 1 + J) rfl hDetAux4 ρ hRhoLift
      hRhoPos l hl hLogBound10 hLogHeight2 hLogBound9 q hq hJInv w hw σ' hσ'
      (fun i => ((residueMap i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => hRhoAux5 i σ' v)
      (Or.inr ⟨hWNeZero.trans hAux6.symm, hAgreementAux, hProdAux5, a, c, J, rfl, hJTraceZero, hJNonneg, hc⟩)
    rw [hWNeZero, hAux6] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (jInv2 W))‖ +
      log⁺ ‖σ' (algebraMap F L (jInv2 W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hSigmaRho⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← hSigmaRho] at key
  have hMainBound := log_norm_prime_le_height_bound hPAux2 ρ _ _ p N A hp hR.pos.1 hR.pole hRhoPos hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) hAux5 60 hPowProd
  rw [height_algebraMap_eq, hq] at hMainBound
  refine quarter_power_bound_of_floor_estimate _ _ _ p l hd hD1 hh hp.two_le hLogBound10 hMuAux2 ?_
  have hCubeLower : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have hDerivAux : 0 ≤ (finrank ℚ F : ℝ) * ht (jInv2 W) := mul_nonneg (Nat.cast_nonneg _) hh
  have hDegreeBound : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) hCubeLower
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at hMainBound ⊢
  push_cast at hMainBound
  nlinarith

end ArithmeticResults
