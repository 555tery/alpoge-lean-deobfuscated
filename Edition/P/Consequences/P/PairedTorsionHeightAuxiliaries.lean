/- Reading edition
Constructs two nonzero elements of controlled height detecting exceptional orders of j and
j − 1728, and combines paired torsion evaluations with local-to-global height estimates.
-/

module
public import P.Consequences.F.FrobeniusMatrixGenericJVariant
public import P.Consequences.H.HeightBoundOrPrimeOneModTwelvePart2
public import P.Consequences.H.HeightAfterSubtracting1728Part3
public import P.Consequences.G.GaloisPrimeNormHeightEstimate
public import P.Consequences.F.FrobeniusConjugatesAndPrimeWeightsPart2
public import P.Consequences.G.GaloisTorsionRepresentationRelationPart2
public import P.Consequences.P.PeriodRatiosExcludeAffineCompatibilityPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
public import P.Consequences.G.GaloisRepresentationOnTorsionPart3
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma exists_height_one_prime_above {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma exists_aux_pair_controlling_j_orders {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), projectiveVanishingOrder q u = 0 → projectiveVanishingOrder q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (projectiveVanishingOrder q j = 0 ∧ projectiveVanishingOrder q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := ht_nonneg j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [ht_one, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [height_sub_1728_le j]

theorem paired_torsion_height_reduction (hT : KroneckerFrickeInputs) (hPAux : PairedTorsionEvaluationData)
    (hPAux2 : LocalToGlobalHeightEstimate)
    (hG3 : SmallSplitPrimeOutsideSet) (hL : LiftStatement) : TorsionPrimeFourthRootBound := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ hDisc hOpenInter hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have hNatAbsLe : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hhNonneg2 : 0 ≤ h := hh ▸ add_nonneg (ht_nonneg _) (ht_nonneg _)
  have hlog : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, huOnePrime, hSurjStd, hSurjStdPrime⟩ := exists_aux_pair_controlling_j_orders (jInv2 W₁)
  obtain ⟨secondVolume, u₂', hu₂, huTwoPrime, hSurjTrans, hSurjTransPrime⟩ := exists_aux_pair_controlling_j_orders (jInv2 W₂)
  have hx : ∀ k, (![u₁, u₁', secondVolume, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', secondVolume, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases fourth_root_bound_or_prime_one_mod_12 hG3 _ hx h hhNonneg2 hsum p hp with hFirstCase2 |
    ⟨hpThreshold, l, q, hl, hLogBound10, hLogHeight2, hLt12, hMuAux2, hLogBound9, hq, hValEq⟩
  · exact hFirstCase2
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, hWNeZero, hAux6, -, -, -, he, hτ, -, hlift⟩ :=
    hPAux F W₁ W₂ σ₀ p hΔ₁ hDisc hpThreshold
  subst hWNeZero hAux6
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, hDisc]
  have hDoubleSwapLamNe : l % 3 = 1 := by omega
  have hLogBound4 : l % 4 = 1 := by omega
  have hj : ∀ i, (jInv2 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv2 (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧
        projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0) := by
    intro i
    have key : jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728 ∨
        (projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧ projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0) := by
      fin_cases i
      exacts [hSurjStdPrime q (hValEq 0) (hValEq 1), hSurjTransPrime q (hValEq 2) (hValEq 3)]
    by_cases h0 : jInv2 (W i) = 0
    · exact Or.inl ⟨h0, hDoubleSwapLamNe⟩
    by_cases h1 : jInv2 (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, hLogBound4⟩)
    rcases key with hAtZero | hFirst | hu
    exacts [absurd hAtZero h0, absurd hFirst h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, hBoundAux⟩ := exists_galois_rep_of_torsion_basis (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, hRho6⟩ := exists_galois_rep_of_torsion_basis (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, hPsiSpec17, hψ⟩ := galoisRep_relation_of_torsion_bases (W 0) (W 1) hΔ₁ hDisc p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ hBoundAux hRho6 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det hpThreshold hPsiSpec17
  obtain ⟨ρ, hRhoLift, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, hLambdaLe, hTauHalf, -⟩ := hτ 0
  obtain ⟨Λ₁, hDeriv5, hτ₁, -⟩ := hτ 1
  have hRBound : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (not_affine_compatible_of_no_scaling (hOpenInter (ι.comp (algebraMap F L))) Λ₀ Λ₁ hLambdaLe hDeriv5 (τ 0)
        (τ 1) hTauHalf hτ₁ X)
  have hRhoNeZero : ρ ≠ 0 := by
    rintro rfl
    exact hRBound (by rw [← hRhoLift, map_zero])
  obtain ⟨w₀, hw₀⟩ := exists_height_one_prime_above (L := L) q
  obtain ⟨sigmaAlg2, hSigmaF⟩ := exists_frobenius_at_of_prime_norm q l hl hq w₀ hw₀
  have hPowProd := degree_le_index_mul_frobenius_sum q l hl hq w₀ hw₀ sigmaAlg2 hSigmaF ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have hAux5 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, IsFrobeniusAt2 l w σ ∧ True},
      WeightedJOrderBound p A N ρ (algebraMap F L (jInv2 (W 0))) (algebraMap F L (jInv2 (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [hBoundAux σ v, hRho6 σ v]
    convert frobenius_matrices_pair hT ι p hpThreshold W hΔ e he τ hτ hR ψ rfl hPsiSpec17 ρ hRhoLift hRhoNeZero
        l hl hLogBound10 hLogHeight2
      hLogBound9 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have hMainBound := log_norm_prime_le_height_bound hPAux2 ρ (algebraMap F L (jInv2 (W 0))) (algebraMap F L (jInv2 (W 1))) p N A hp
    hR.pos.1 hR.pole hRhoNeZero hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hAux5 1 hPowProd
  · rw [height_algebraMap_eq, height_algebraMap_eq, ← hh, hq] at hMainBound
    rw [hNatAbsLe] at hMuAux2 ⊢
    refine quarter_power_bound_of_floor_estimate _ _ h p l hd hD hhNonneg2 hp.two_le hLogBound10 hMuAux2 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg hhNonneg2 (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have hFieldAux : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at hMainBound
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hSigmaRho⟩ := hconj σ
    rw [hSigmaRho, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end ArithmeticResults
