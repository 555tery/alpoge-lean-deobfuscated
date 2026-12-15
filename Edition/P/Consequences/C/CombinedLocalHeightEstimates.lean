/- Reading edition
Combines local arithmetic and evaluation ratio estimates using explicit inequalities that
absorb auxiliary height contributions into larger polynomial bounds.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.L.LocalBoundsPipelineStatements
import P.Consequences.P.ParameterBoundsForDerivationEstimates
import P.Consequences.R.ResidueRatioHeightBound
import P.Consequences.A.AuxiliaryParameterCountAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset
  ArithmeticResults.Curves2.QuotientSizeBounds

private theorem absorb_auxiliary_height_terms {T₀ T a towerBound4 C Hc ℓ κ H₀ H E BoxInputIndex shareChannel levelStepCount : ℝ}
    (hT₀ : 1 ≤ T₀) (hTLeSq : T₀ ≤ T) (ha : a ≤ T₀) (hParamNonneg3 : 0 ≤ towerBound4) (hPowerBound : towerBound4 ≤ T₀) (hCNonneg : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (hHeightNonneg16 : 0 ≤ Hc) (hHEstimate : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (hEllNonneg : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (hInitialHeightNonneg : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ levelStepCount)
    (hLocalBound : 1000 * T₀ ^ 10 ≤ BoxInputIndex) (hLProdLower : 1000 * T ^ 10 ≤ shareChannel) :
    a * (1 + H₀ + (E + towerBound4 * (C * Hc / levelStepCount + 2 * ℓ))) ≤ BoxInputIndex * (1 + H₀ + E + H /
        levelStepCount) + shareChannel ∧
      κ * (E + (C * Hc / levelStepCount + 2 * ℓ)) ≤ BoxInputIndex * (E + H / levelStepCount) + shareChannel := by
  have hkReal : 0 < levelStepCount := by linarith
  have hh' : 0 ≤ H / levelStepCount := div_nonneg hH hkReal.le
  have hLeEstimate : 1 / levelStepCount ≤ 1 := by rw [div_le_one hkReal]; exact hk
  have hInvNonneg5 : 0 ≤ 1 / levelStepCount := by positivity
  have hT0 : 0 ≤ T₀ := by linarith
  have hCAux4 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC hHEstimate hHeightNonneg16 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have hXZero : 0 ≤ C * Hc / levelStepCount := by positivity
  have hX : C * Hc / levelStepCount ≤ 8 * T₀ ^ 4 * (1 + H / levelStepCount) := by
    calc C * Hc / levelStepCount ≤ 8 * T₀ ^ 4 * (1 + H) / levelStepCount := div_le_div_of_nonneg_right hCAux4 hkReal.le
      _ = 8 * T₀ ^ 4 * (1 / levelStepCount + H / levelStepCount) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / levelStepCount) := by gcongr
  have hFourLe : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hTSixth : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hTNegEight : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have hT1 : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have hOneLeT9 : 1 ≤ T := hT₀.trans hTLeSq
  have hTPow5 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT9 (by norm_num)
  have hT0FourLe : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have hT0SqLe : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ hOneLeT9 (by norm_num)
  have hTTen : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / levelStepCount := by positivity
    have hinner : 1 + H₀ + (E + towerBound4 * (C * Hc / levelStepCount + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / levelStepCount)) + 2 * T₀ * T := by
      have : towerBound4 * (C * Hc / levelStepCount + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / levelStepCount) + 2 * T) :=
        mul_le_mul hPowerBound (by linarith) (by positivity) hT0
      linarith
    have hSumNonneg : 0 ≤ 1 + H₀ + (E + towerBound4 * (C * Hc / levelStepCount + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + towerBound4 * (C * Hc / levelStepCount + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / levelStepCount)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner hSumNonneg hT0
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / levelStepCount) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / levelStepCount) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / levelStepCount) :=
            mul_le_mul hT1 (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / levelStepCount) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / levelStepCount) := by
            have : 1 + H / levelStepCount ≤ 1 + H₀ + E + H / levelStepCount := by linarith
            have := mul_le_mul hTSixth this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ BoxInputIndex * (1 + H₀ + E + H / levelStepCount) + shareChannel := by
          have : 9 * T₀ ^ 10 ≤ BoxInputIndex := by linarith [pow_nonneg hT0 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / levelStepCount + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / levelStepCount) + 2 * T := by linarith
    have hSumNonneg : 0 ≤ E + (C * Hc / levelStepCount + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / levelStepCount + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / levelStepCount) + 2 * T) :=
          mul_le_mul hκ hinner hSumNonneg (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / levelStepCount) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ BoxInputIndex * (E + H / levelStepCount) + shareChannel := by
          have e1 : 8 * T₀ ^ 4 * E ≤ BoxInputIndex * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg hT0 10]
          have e2 : 64 * T₀ ^ 8 * (H / levelStepCount) ≤ BoxInputIndex * (H / levelStepCount) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg hT0 10]
          have e3 : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ shareChannel := by
            have : T₀ ^ 8 ≤ T ^ 10 := hTNegEight.trans (pow_le_pow_left₀ hT0 hTLeSq 10)
            linarith
          linarith

private theorem auxiliary_factor_le_explicit (towerBound4 I : ℕ) : heightConstant2 towerBound4 I ≤ 10 ^ 6 *
    (1 + I * 2 ^ I) * (towerBound4 + 1) ^ 2 := by
  unfold heightConstant2
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ towerBound4 + 1 := by linarith [(Nat.cast_nonneg towerBound4 : (0 : ℝ) ≤ towerBound4)]
  have h3 : (towerBound4 + 1 : ℝ) ≤ (towerBound4 + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (towerBound4 + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (towerBound4 + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (towerBound4 + 1) ^ 2 := by gcongr

private theorem ht_nonneg8 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem model_height_nonneg2 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height2 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg8 _

set_option maxHeartbeats 4000000 in
theorem assemble_local_height_estimates : MainPipelineReduction := by
  intro hpf hFactor2 hDivBound hFactor hSeparation5 hUltrametric hMaximal5 exists_step_family hgauge
      eval_bound_of_lift cover_bound_of_gauge low_bound_of_cover
    hbl hEvalEq hpe hee hLe3 hFrameEstimate hgd hgEq hgs hSign5 hQuot3 G G' hIndexJ hrep hcov hParamBound2 hfh hFunAux heAux
  classical
  have hLift2 : Lift G G^[99] := ⟨hIndexJ.1, fun _ => le_rfl⟩
  have hData4 := eval_bound_of_lift hbl hQuot3 hEvalEq hgd hgEq G G^[99] hLift2 hrep
  have hCoverBound3 := cover_bound_of_gauge hgauge hFactor2 hbl hpe hee hLe3 hFrameEstimate hgd hgs hSign5 G
      G^[99] hLift2 hrep hcov hParamBound2 hfh hFunAux heAux
  have hLow4 := low_bound_of_cover hbl hEvalEq hFrameEstimate G G^[99] hLift2 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ hAtomCount2 hIterAux3 hq hThreeCases hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.Index2 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ genus2 F K := by rw [(hFrameEstimate F K 𝓑).2.2.2.1 hAtomCount2.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans hAtomCount2.card_le
  have hInitialHeightNonneg : 0 ≤ H₀ := (model_height_nonneg2 P₀).trans hAtomCount2.height_le
  have hH : 0 ≤ H := hInitialHeightNonneg.trans hIterAux3
  have hgLe : g ≤ G^[99] g := ((hbl G hIndexJ.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, offData, B₁, hn₁, hΦ₁, hCurveMem, hB₁, hCurveData⟩ :=
    hData4 F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ hAtomCount2 hIterAux3 hq hThreeCases hM ho ha
  obtain ⟨n₂, Φ₂, Λ, rightIndices, Sc, exceptionalSets, h, r, N, B₂, hn₂, hΦ₂, hLambdaCont, hΛ, hLambdaMem3,
      hScCard, hScSpec, hQuotRule, hh,
    hr, hNBound, hN, hB₂, hch⟩ := hCoverBound3 F K 𝓑 P₀ y g k H₀ H q M P j hAtomCount2 hIterAux3 hq hThreeCases ⟨a₀⟩ hM
  obtain ⟨candidates, S₀, B₃, hCandCard, hCandidatesMem, hSZero, hBoundG, hlo⟩ := hLow4 F K 𝓑 P₀ y g H₀ hAtomCount2 hgen
  obtain ⟨coverSet, IsIrreducibleClosed, hCoverCard3, hDerivCompat4, hSApply, hcSpec⟩ := hcov F K 𝓑 P₀ y g H₀ hAtomCount2
  have hExceptional4 : ∀ f ∈ Λ, ∃ KernelContext : Set (points2 F K), KernelContext.encard ≤ G (G^[99] g) ∧ ∀ O ∉ KernelContext,
      ht (residueValue O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (residueValue O 𝓑.t) + ht (residueValue O y)) :=
    fun f hf => (derivative_compatible_and_value_bound hrep hAtomCount2 hgLe (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! exceptSet hBAux9 hExceptSpec using hExceptional4
  set auxSet : Finset K := insert 𝓑.t coverSet with hAuxSet
  set auxMap : Finset K := (candidates ∪ auxSet) ∪ (candidates ∪ auxSet).image 𝓑.D with hTransform2
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ auxMap with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have hPhiSpec2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have hPhiMap4 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have hPhiNatAdd : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have hPartialNe : ∀ i, ∀ u ∈ exceptionalSets i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (hQuotRule i u hu).2.2, (hLambdaMem3 _ (hQuotRule i u hu).2.1).1⟩
  have hDNeZero4 : ∀ u ∈ auxSet, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.hTrans4]; exact one_ne_zero
    · exact (hDerivCompat4 u hu).1
  obtain ⟨Ξ, stepLevel, hT, hT', hsub, hdiff, hwAux7, hUnique2⟩ :=
      exists_step_family hgEq F K hAtomCount2.saturated_of_lift_base 𝓑 hAtomCount2.smooth M P j o a₀ a₁ ho
    ha exceptionalSets candidates auxSet hPartialNe (fun u hu => (hCandidatesMem u hu).1) hDNeZero4
  set dt : P.L := (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ auxMap).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => ratio_const_of_sq_eq P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (ratio_const_of_sq_eq P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => normalizedFactor2 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.Index2 × M =>
      normalizedEvaluation P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := offData ∪ rightIndices ∪ U with h𝒰
  set S : Finset F := Sc ∪ IsIrreducibleClosed ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (points2 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, exceptSet f with hB
  have hNondegAux : ∀ i, ∀ f ∈ auxMap, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have hJointNondeg : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l hIL => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, hIL⟩, rfl⟩))))))
  have hStepLe2 : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hContainment : ∀ i ∉ insert o (Set.range j), ratio_const_of_sq_eq P j o a₀ a₁ i ∈ U ∧
      P.pd (.inr i) (ratio_const_of_sq_eq P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have hUSub6 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have hRightSub : ∀ u ∈ rightIndices, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have hXiSub : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ stepLevel i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases hUnique2 i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨hRightSub _ (hQuotRule i u hc).1, hRightSub _ (hQuotRule i u hc).2.1⟩
    · refine ⟨hUSub6 _ (hNondegAux i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.pd_apply_x]
      rw [hpd]
      exact hUSub6 _ (hNondegAux i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨hUSub6 _ (hJointNondeg i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.pd_apply_x, Ne.symm hl, 𝓑.hTrans4]
      rw [hpd]
      exact hUSub6 _ hStepLe2
    · exact ⟨hUSub6 _ (hContainment i hi).1, hUSub6 _ (hContainment i hi).2⟩
  have hDegTau := QuotientSizeBounds.auxiliary_parameter_count_bound hbl hQuot3 hgEq hIndexJ hrep P j o a₀ a₁
      hAtomCount2 hIterAux3 hM ho ha hg2 hInitialHeightNonneg hH hgLe
    hn₁ hΦ₁ hCurveMem hB₁ hn₂ hΦ₂ hLambdaCont hLambdaMem3 hScCard hScSpec hNBound hN hB₂ hCandCard hCandidatesMem
        hSZero hBoundG hCoverCard3 hDerivCompat4 hSApply hBAux9 hT hT' hdiff auxMap Ψ hTransform2 hΨ
    Φ hPhiSpec2 hPhiMap4 hPhiNatAdd (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, stepLevel, B, hDegTau.1, hDegTau.2.1, hDegTau.2.2.1, hDegTau.2.2.2.1, hT, hT',
    hXiSub, hDegTau.2.2.2.2, ?_⟩
  intro x z E hE hx hRealization hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ exceptSet f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have hAevalZero15 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have hPsiMem17 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← hPhiNatAdd f hf]; exact hAevalZero15 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = residueValue (x i) f :=
    fun i f hf => hRealization.mem (.inr i) f hf
  have hAnalyticAux : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.NumberFieldPlaces.val_eq_zero_of_not_mem z hn)
  have hU3 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (hUSub6 u hu)
  have hAuxSubPsi : ∀ f ∈ auxMap, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have hSMem6 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hDSMem : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have hAuxSetClosed : ∀ u ∈ auxSet, u ∈ auxMap ∧ 𝓑.D u ∈ auxMap := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have hCandClosed : ∀ u ∈ candidates, u ∈ auxMap ∧ 𝓑.D u ∈ auxMap := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, residueValue (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (hPsiMem17 i f hf)).2.symm
  obtain ⟨hDetAux4, hCurveSpec, hCurveVal⟩ := hCurveData x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← hPhiSpec2]; exact hAevalZero15 i _⟩) hRealization
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, hCmLe, hChoiceNe⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← hPhiMap4]; exact hAevalZero15 i _⟩) hRealization
    (fun u hu => hz u (hRightSub u hu))
  set valSet : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => residueValue (x p.1) p.2) with hValSetDef
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with hHEstimate
  have hGOne : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have hGCastNonneg : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have hHeightNonneg16 : 0 ≤ Hc := by rw [hHEstimate]; positivity
  have hHtLe6 : ∀ s ∈ Sc ∪ valSet, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (hScSpec s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [hHEstimate]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := hExceptSpec f hf (x i) ((hxB i).2.2.2 f hf)
      have htLower := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have hSq := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ hGCastNonneg; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [hHEstimate]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ auxSet, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have hVal2 : ∀ u ∈ coverSet, residueValue (x i) u ≠ 0 := fun u hu => by
      have hu1 := (hAuxSetClosed u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (hAuxSubPsi u hu1)]; exact hU3 _ (hNondegAux i u hu1)
    have hControl : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((hcSpec (x i) H (hx i).2.1 hVal2) w.1).2 hControl
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := hAuxSetClosed u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (hAuxSubPsi u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (hSMem6 a), ev i _ (hAuxSubPsi _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (hPsiMem17 i _ (hSMem6 a))).1
      have rho_inv_mul_rho := (hmem i _ (hPsiMem17 i _ (hDSMem b))).1
      have hBound2_2 := (hmem i _ (hPsiMem17 i _ (hSMem6 b))).1
      have hMul2 := (hmem i _ (hPsiMem17 i _ (hDSMem a))).1
      have hWAux : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (hPsiMem17 i _ (hSMem6 a)) (hPsiMem17 i _ (hDSMem b)))
          (mul_mem (hPsiMem17 i _ (hSMem6 b)) (hPsiMem17 i _ (hDSMem a)))
      have hW : residueValue (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b) := by
        rw [← (hmem i _ hWAux).2, map_sub, map_mul, map_mul,
          ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.NumberFieldPlaces.val_sub17 z
              (z.A.mul_mem m1 rho_inv_mul_rho) (z.A.mul_mem hBound2_2 hMul2),
          ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.NumberFieldPlaces.mem_and_val_mul z m1 rho_inv_mul_rho,
          ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.NumberFieldPlaces.mem_and_val_mul z hBound2_2 hMul2]
        unfold mul_vec_eq_of_cm_fixed_torsion; ring
      rw [hW, ev i _ (hAuxSubPsi _ hu'.2)] at h1
      exact h1
  have hAMem10 : ∀ i a, mul_vec_eq_of_cm_fixed_torsion P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (hPsiMem17 i _ (hSMem6 a))).1, (hmem i _ (hPsiMem17 i _ (hDSMem a))).1⟩
  have hUAux5 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hDtMem : dt ∈ z.A := hAnalyticAux _ (hU3 _ hUAux5)
  have hDtInvMem : dt⁻¹ ∈ z.A := hRealization.inv _ hDtMem (hU3 _ hUAux5)
  have hadj : ∀ a b, (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.Index2 𝓑.Index2 z.A := fun b c => ⟨mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b, (hAMem10 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, inverseEvaluationEntry P j a b ∈ z.A := fun a b => by
    unfold inverseEvaluationEntry
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem hDtInvMem (hadj a b)
  have hOutside4 : ∀ a, ∀ i ∉ Set.range j, normalizedEvaluation P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), normalizedFactor2 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (hScSpec s hs).1
    · exact (hSApply s hs).1
    · exact (hSZero s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨hSingle4, hRest⟩ := residue_ratio_height_bound hpf hFactor2 hDivBound hFactor hSeparation5 hUltrametric
      hMaximal5 P j o a₀ a₁ k ho z S Sc valSet
    Ξ stepLevel exceptionalSets auxSet candidates c h m e r N E Hc hRealization.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff hwAux7
    (fun i u hu => ⟨hz _ (hXiSub i u (Finset.mem_union.1 hu)).1, hz _ (hXiSub i u (Finset.mem_union.1 hu)).2⟩)
    hAMem10 hdc (fun a i hi => hU3 _ (hOutside4 a i hi)) (fun i => hz _ (hRightSub _ (hh i)))
    (fun i hi => hU3 _ (hUS i hi)) hCmLe hr hNBound hRealization.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) hHtLe6 hHeightNonneg16 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' hLambdaBound hXiAux => (hChoiceNe w μ hw hμ).1 ν hν hS'
      (fun i f hf => hLambdaBound _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) hXiAux,
      (hChoiceNe w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨hB7, hIterMono2, hIterLeShift, -, hIterPos3, h2g, hLProdLower, hLocalBound⟩ := iterate_growth_bounds hbl hIndexJ g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNBound
  have hEllNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hB7 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have hGLeIter3 : g ≤ G^[110] g := by simpa using hIterMono2 0 (by norm_num) g le_rfl
  have hOneLeIter : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have hWeightAux : (g : ℝ) ≤ G^[110] g := by exact_mod_cast hGLeIter3
  have hLeSq : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have hIterSq : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have haSpec : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast hIterMono2 99 (by norm_num) g le_rfl
  have hNestedLe : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast hIterMono2 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have hIndexCardLe2 : (Fintype.card 𝓑.Index2 : ℝ) ≤ g := by exact_mod_cast hAtomCount2.card_le
  have hC : ((Sc.card : ℝ) + valSet.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : valSet.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have hFirst : (valSet.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast hLambdaCont
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast hScCard
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans hWeightAux) (h2.trans haSpec) (Nat.cast_nonneg _) (by linarith)
    linarith
  have hHcBound : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [hHEstimate]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right haSpec (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul hNestedLe (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right hLeSq (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have e3 : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : heightConstant2 (Fintype.card M) (Fintype.card 𝓑.Index2) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (auxiliary_factor_le_explicit _ _).trans ?_
    have hPowTwoLe2 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.Index2 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hAtomCount2.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.Index2 : ℝ) * 2 ^ Fintype.card 𝓑.Index2 ≤ g * 2 ^ g :=
        mul_le_mul hIndexCardLe2 hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul hWeightAux hPowTwoLe2 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have h6 : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have hkBound5 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hTenPowLe2 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast hLocalBound
  have hTenPowLeShift : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast hLProdLower
  have hIterLeShiftReal : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hIterLeShift
  have hALe := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => absorb_auxiliary_height_terms (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (towerBound4 := Fintype.card M) (C := Sc.card + valSet.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (BoxInputIndex := G' g) (shareChannel := G' (g + k)) (levelStepCount := k + 1)
    hOneLeIter hIterLeShiftReal haSpec (Nat.cast_nonneg _) (hMg.trans hWeightAux)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC hHeightNonneg16 hHcBound hEllNonneg
    (by exact_mod_cast hℓ) hκ' hInitialHeightNonneg hH hE hkBound5 hTenPowLe2 hTenPowLeShift
  refine ⟨fun i => ?_, hDetAux4, hCurveSpec, fun i hi => ⟨(hCurveVal i hi).1, (hCurveVal i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(hCurveVal i hi).2.2 i' hi', ?_⟩⟩⟩
  · have hLowApp := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) hRealization.const
      (fun f => ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.EvaluationDerivatives.pd_coordinate_self P i f) hRealization.inv
      (fun u hu => ⟨hPsiMem17 i u (hAuxSubPsi u (hCandClosed u hu).1), hPsiMem17 i _ (hAuxSubPsi _ (hCandClosed u hu).2), by
        rw [ev i u (hAuxSubPsi u (hCandClosed u hu).1)]; exact hU3 _ (hNondegAux i u (hCandClosed u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hHeightNonneg16) (by linarith)) (by linarith)))) (hSingle4 i)
    have hy0 := ht_nonneg8 (residueValue (x i) y)
    have := (hALe _ hκ).1
    linarith
  · have h1 := (hRest i hi i hi).1 a
    have := (hALe _ hκ).2
    linarith
  · have h1 := (hRest i hi i' hi').2
    have := (hALe _ hκ).2
    linarith

end ArithmeticResults.Curves2
