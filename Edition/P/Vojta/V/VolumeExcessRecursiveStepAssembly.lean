/- Reading edition
Combines rational place estimates, exceptional prime control, differential extensions, and
bracket estimates to establish the recursive step used in volume excess induction.
-/

module
public import P.Vojta.D.DescentBudgetArithmetic
public import P.Vojta.R.RankDescentHeightEstimates
public import P.Vojta.R.ReindexingAndTripleProductBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria AtlasAssemblyReduction CutWeightBasics
open Fintype (card)

theorem assemble_volume_excess_recursion : AtlasAssemblyReduction := by
  intro hPL hB2 hSubsetF hGEstimate hG0 hFH hIntegral10 hSizeAux hPairNondeg hXBound5 hAdjoin4 hTransfer13 hDF hConstruction5 hCB hLargeBound hTLe4 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka hInd2 hA hReduction9 hDerivSpec2 hG hInitial5 hΛ hMinimal
  obtain ⟨rescaledSupportFiber, hFiberSpec, hHeightAux2, hInv⟩ := hDerivSpec2
  obtain ⟨θ, hTheta, hθ⟩ := hMinimal
  have hX : 2 ≤ X := hReduction9.2.2.2.1
  have hSLeA : 𝒢.s ≤ a' := hReduction9.1
  have hALeL2 : a' ≤ L := hReduction9.2.1
  have hLBound : 0 < L := hReduction9.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) hTheta
    · exact h
  have hsAux6 : 𝒢.s ≤ card ι := by simpa using hFiberSpec.fintype_card_le_finrank
  have hIotaA : card ι ≤ a := rescaledSupportFiber.1.1
  have hrs : r + card β = 𝒢.s := by simpa using hHeightAux2.2
  have hra : r ≤ a := by omega
  have hFix2 := (up_dominates_budget_terms hra hka).trans hInd2
  obtain ⟨h4, hArith2, hPowLe⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at hFix2 ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at hFix2 ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (one_le_endpoint_cut_weight a' 10).trans hA
  have hPowBound2 : endpointCutWeight a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have hTen : ∀ N, N ≤ endpointCutWeight a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans hPowBound2).trans (Nat.le_mul_of_pos_right _ hLBound)
  have hMulLBound : ∀ N, N ≤ endpointCutWeight a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans hPowBound2)
  have hPowerLower4 : 1 + endpointCutWeight a' 9 ≤ endpointCutWeight a' 10 := by simpa [endpoint_cut_weight_zero] using cutWeight_add_le_succ_max a' 0 9
  have hcLarge : ∀ N, N ≤ endpointCutWeight a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N hLBound) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (hPowerLower4.trans hPowBound2))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ endpointCutWeight a' 10 := fun N hN =>
    have h1 : a' ≤ endpointCutWeight a' 1 := le_endpoint_cut_weight_of_one_le le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ endpointCutWeight a' 1 * endpointCutWeight a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = endpointCutWeight a' 2 := (endpoint_cut_weight_add a' 1 1).symm
      _ ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono_right3 a' (by norm_num)
  have hIndexJ : ∀ N, N ≤ endpointCutWeight a' 10 → (N : ℝ) ≤ J := fun N hN => nat_le_budget_of_specialization hReduction9 (hTen N hN)
  have hDepthOne := ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hReduction9).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (rescaledSupportFiber.1.2 l).2
  have hfR : ∀ l, 𝒢.weightedSimplex X L (f l) := fun l => (rescaledSupportFiber.1.2 l).1
  have hLocalFour : 𝒢.Admissible4 a' X L 4 := (hDepthOne a' L 0 hSLeA hALeL2 hLBound).2.1 4 (hcLarge _ (endpoint_cut_weight_mono_right3 a' (by norm_num)))
  have hDerivSpan : ∀ (germ2 : Germ ℚ) (d : Derivation ℚ germ2.K germ2.K), d ∈ Submodule.span germ2.K (Set.range germ2.D) :=
    fun germ2 d => by
      rw [(hSizeAux ℚ germ2 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSumRowsIndep : LinearIndependent ℚ (𝒢.importedIteratedJumpAckermannBound (Sum.elim v u) f).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalFour (by simpa using hSLeA) hHeightAux2.1 (basis_derivations_bounded hSizeAux 𝒢 hX) hfR
      (fun _ => hDerivSpan 𝒢 _) hFiberSpec
  have hIndependent4 : LinearIndependent ℚ (𝒢.importedIteratedJumpAckermannBound v f).row := by
    rw [derivMatrix_sumElim_eq_fromRows] at hSumRowsIndep
    exact hSumRowsIndep.comp Sum.inl Sum.inl_injective
  have hng : ¬ DeterminantDecayBound (𝒢.z.val ∘ f) (emptyRowMatrix ι) (𝒢.importedIteratedJumpAckermannBound v f) (2 * J) :=
    not_gap_of_rank_descent hTransfer13 hG0 hGEstimate hSizeAux hPairNondeg ha0
      ((hDepthOne a L _ (hsAux6.trans hIotaA) (by omega) hLBound).1
        (hMulLBound _ ((endpoint_cut_weight_mono_left2 9 (by omega)).trans (endpoint_cut_weight_mono_right3 a' (by norm_num)))))
      ⟨rescaledSupportFiber, hFiberSpec, hHeightAux2, hInv⟩ hG hInitial5
  have hHeight := inverse_logDeriv_height_le hFH _ _ θ hx rescaledSupportFiber.2 (hIndexJ _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := exists_log_minor_inv_mul_vec_bound hPL hB2 hSubsetF _ _ θ _ hx hIndependent4 hθ none
  set M₀ := ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound v f) I₀ with hM5
  set γ₀ := M₀⁻¹ *ᵥ θ with hGammaNonneg2
  have hMulVecEq3 : M₀ *ᵥ γ₀ = θ := by
    rw [hGammaNonneg2, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => hTheta (by rw [← hMulVecEq3, h, mulVec_zero]))

  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have hLogDouble : 0 < endpointCutWeight a' 6 * L := Nat.mul_pos (endpoint_cut_weight_pos2 a' 6) hLBound
  obtain ⟨𝒢', ε, c, X', L', hXBound11, hLLe2, -, hs', hc, hT, hStepBounds2⟩ :=
    hAdjoin4 𝒢 a' X (endpointCutWeight a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := endpoint_cut_weight_mono_right3 a' (show 3 ≤ 10 by norm_num); omega)
      ((hDepthOne a' _ _ hSLeA (hALeL2.trans (Nat.le_mul_of_pos_left L (endpoint_cut_weight_pos2 a' 6))) hLogDouble).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (doubled_pow_cut_weight_le hr h4 hA)))
  have hX' : 2 ≤ X' := hStepBounds2.2.2.2.1
  have hSPrimeLeA : 𝒢'.s ≤ a' := hStepBounds2.1
  have hLGt : L ≤ L' := (Nat.le_mul_of_pos_left L (endpoint_cut_weight_pos2 a' 6)).trans hLLe2
  have hWeightLeLPrime : endpointCutWeight a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ hLBound).trans hLLe2
  have hALeLPrime : a' ≤ L' := hALeL2.trans hLGt
  have hLNonneg : 0 < L' := hLBound.trans_le hLGt
  have hLocalAux10 := ((hSizeAux ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ hStepBounds2).2
  have hLPrimeAddBound : L' + endpointCutWeight a' 6 ≤ 2 * A * L' :=
    calc L' + endpointCutWeight a' 6 ≤ L' + L' := Nat.add_le_add_left hWeightLeLPrime _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have hLocalRange : ∀ L₁ k₁, L₁ + endpointCutWeight a' k₁ ≤ L' + endpointCutWeight a' 6 → L' ≤ L₁ → 𝒢'.Admissible4 a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (hLocalAux10 a' L₁ 0 hSPrimeLeA (hALeLPrime.trans h') (hLNonneg.trans_le h')).2.1 k₁ (h.trans hLPrimeAddBound)
  have hc3 : ∀ j, j ≤ 5 → L' + endpointCutWeight a' j + endpointCutWeight a' 1 ≤ L' + endpointCutWeight a' 6 := fun j hj => by
    have h1 := cutWeight_add_le_succ_max a' j 1
    have h2 : endpointCutWeight a' (max j 1 + 1) ≤ endpointCutWeight a' 6 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hWeightFive : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + endpointCutWeight a' j + endpointCutWeight a' j' ≤ L' + endpointCutWeight a' 5 := fun j j' hj hj' => by
    have h1 := cutWeight_add_le_succ_max a' j j'
    have h2 : endpointCutWeight a' (max j j' + 1) ≤ endpointCutWeight a' 5 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hWeightStep4 : ∀ j, j ≤ 5 → L' + endpointCutWeight a' 5 + endpointCutWeight a' j ≤ L' + endpointCutWeight a' 6 := fun j hj => by
    have h1 := cutWeight_add_le_succ_max a' 5 j
    have h2 : endpointCutWeight a' (max 5 j + 1) ≤ endpointCutWeight a' 6 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hValZero : ∀ germ2 : Germ ℚ, germ2.z.val 0 = 0 := fun germ2 => by
    simp only [ArithmeticCore.V.RationalPoint2.val, germ2.z.A.zero_mem, ↓reduceDIte]
    exact map_zero germ2.z.φ
  have hValOne3 : ∀ germ2 : Germ ℚ, germ2.z.val 1 = 1 := fun germ2 => by
    simp only [ArithmeticCore.V.RationalPoint2.val, germ2.z.A.one_mem, ↓reduceDIte]
    exact map_one germ2.z.φ
  obtain ⟨n₁, v', u', hB', hlift, hLiftAux13⟩ :=
    hConstruction5 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨grid_boundary_mono (by omega) hXBound11 hLGt hHeightAux2.1, hHeightAux2.2⟩
  have hLiftInl : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have hLocalTwo2 : 𝒢.Admissible4 a' X L 2 := (hDepthOne a' L 0 hSLeA hALeL2 hLBound).2.1 2 (hcLarge _ (endpoint_cut_weight_mono_right3 a' (by norm_num)))
  have hFamily6 : 𝒢.GridBoundary X L v := grid_boundary_comp_injective hHeightAux2.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.NonexceptionalSUnitValuationBound a' X L f := nonexceptional_s_unit_valuation_bound_mono (by omega) (by omega) le_rfl le_rfl rescaledSupportFiber.1
  have hVfMem : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) hLocalTwo2 (hfR l) (fun m => hFamily6.2 i m)).1
  have hImageProp : ∀ l, 𝒢'.weightedSimplex X' L' (ε.j (f l)) := fun l =>
    hXBound5.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (weighted_simplex_mono (by omega) hXBound11 hLGt (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (embedding_mem_and_val ε (hfR l).1).2
  have hImageFamily : 𝒢'.NonexceptionalSUnitValuationBound a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨hImageProp l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (hImageFamily.2 l).2 (by simp [h0, hValZero])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have hGSimplex : ∀ i, 𝒢'.weightedSimplex X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using weighted_simplex_one (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have hValG2 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, hValOne3]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have hVPrime : 𝒢'.GridBoundary X' L' v' := grid_boundary_comp_injective hB'.1 Sum.inl Sum.inl_injective

  obtain ⟨channelSide, finalCost, b, hbF, hSpanAux8, hCardLe19⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (hLocalRange L' 4 (by have := endpoint_cut_weight_mono_right3 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => hImageFamily.2 (I₀ i)⟩ hGSimplex hVPrime (hLiftAux13 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => exists_derivation_with_logDerivs ε f I₀ v v' hSizeAux hLocalTwo2 hFamily6 hfU hLiftInl hI₀ y)
    (fun d hd h => derivation_eq_zero_of_kills_generators ε f I₀ v v' hSizeAux hLocalTwo2 hFamily6 hfU hLiftInl hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with hRDef
  have hRBound : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have hPowerUpper : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have hYBound16 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans hPowLe
  have hBoxMem4 : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (hPowerUpper.trans hYBound16)
  have hThreeR : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans hPowLe).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => lifted_pairing_mem_and_val ε f I₀ v v' hSizeAux hLocalTwo2 hFamily6 hfU hLiftInl g₀ (fun i => (hGSimplex i).1) i
  have hgEq : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, hValG2, mulVec_smul, ← hM5, hMulVecEq3]
  have hRewrite5 : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hPreimageEq : 𝒢'.importedIteratedJumpAckermannBound (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.importedIteratedJumpAckermannBound v f := by
    ext i l
    simp only [Germ.importedIteratedJumpAckermannBound, Matrix.of_apply, Function.comp_apply, hLiftInl]
    exact (embedding_mem_and_val ε (hVfMem i l)).2
  obtain ⟨n, f', hNBound13, hFPrime3, hγ⟩ := hTLe4 𝒢' a' X' (L' + endpointCutWeight a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (hLocalRange _ 4 (by have := hWeightFive 3 4 (by norm_num) (by norm_num); have := endpoint_cut_weight_mono_right3 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    hBoxMem4 (nonexceptional_s_unit_valuation_bound_mono (by omega) le_rfl le_rfl (by omega) hImageFamily)
    (grid_boundary_mono (by omega) le_rfl (by omega) (grid_boundary_comp_injective hVPrime Sum.inl Sum.inl_injective))
    (fun i => weighted_simplex_log_deriv_pairing hSizeAux _ _ _ (hLocalRange L' 2 (by have := endpoint_cut_weight_mono_right3 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      hThreeR (fun i => hImageProp _) hGSimplex (fun m => hVPrime.2 _ m))
    (fun I hI => by
      rw [hRewrite5, hPreimageEq] at hI ⊢
      rw [hgEq, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact hHeight I hI)

  have hLogBound11 : L' + endpointCutWeight a' 3 + endpointCutWeight a' 4 ≤ L' + endpointCutWeight a' 5 := hWeightFive 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + endpointCutWeight a' j + endpointCutWeight a' j' ≤ L' + endpointCutWeight a' 6 := fun j j' hj hj' => by
    have := hWeightFive j j' hj hj'
    have := endpoint_cut_weight_mono_right3 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + endpointCutWeight a' 5 with hL₂
  have hLPrimeLe : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.weightedSimplex X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, logDerivPairing (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ ratioCombinationsInRange R F γ := fun I hI => by
    obtain ⟨γ, hGammaLevel, hGammaSpan, hGammaEq13, hγt⟩ := hγ I (by rwa [hRewrite5, hPreimageEq])
    refine ⟨γ, fun i => weighted_simplex_mono (by omega) le_rfl hLogBound11 (hGammaLevel i), ?_, hGammaEq13, ?_⟩
    · rw [hGammaSpan, hRewrite5, hPreimageEq, hgEq, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, hGammaEq13, hγt⟩ := hγ' I₀ hI₀
    have hGammaStep : γ = g₀ := pairing_injective_on_lifted ε f I₀ v v' hSizeAux hLocalTwo2 hFamily6 hfU hLiftInl hI₀ γ g₀ hGammaEq13
    rw [hGammaStep] at hγt
    intro i
    simpa [hg₀, i.2] using mem_range_or_succ_mem_range hRBound F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, hS3⟩ := hIntegral10 ι (𝒢.z.val ∘ f) R
  have hLocalPrimeFour : 𝒢'.Admissible4 a' X' L₂ 4 := hLocalRange L₂ 4 (hWeightStep4 4 (by norm_num)) hLPrimeLe
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := hNBound13.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hIotaA) _))
  have hFBound : ∀ l, 𝒢'.weightedSimplex X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hImageProp l), (hImageFamily.2 l).2⟩
    · exact ⟨weighted_simplex_mono (by omega) le_rfl hLogBound11 (hNBound13.2 l).1, (hNBound13.2 l).2⟩
  have hCover : 𝒢'.NonexceptionalSUnitValuationBound a' X' L₂ F := ⟨by simp; omega, hFBound⟩
  have hBBoundary : 𝒢'.GridBoundary X' L₂ b :=
    grid_boundary_mono (by omega) le_rfl (by have := endpoint_cut_weight_mono_right3 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have hVPrimeExtended : 𝒢'.GridBoundary X' (L' + endpointCutWeight a' 4) v' := grid_boundary_mono (by omega) le_rfl (Nat.le_add_right _ _) hVPrime
  have hBasisProperty2 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← hSpanAux8]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, hNReal, hNAux⟩ := exists_weighted_simplex_coeffs_of_mem_span hPairNondeg (hLocalRange _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    hVPrimeExtended hbF.2 hBasisProperty2
  have hSumCardLe : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact hSPrimeLeA
  have hSumBoundary : 𝒢'.GridBoundary X' L₂ (Sum.elim v' u') := grid_boundary_mono (by omega) le_rfl hLPrimeLe hB'.1
  have hLiftRowsIndep : LinearIndependent ℚ (𝒢'.importedIteratedJumpAckermannBound (Sum.elim v' u') F).row :=
    lifted_rows_independent hSizeAux hPairNondeg ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF hLocalTwo2 hLocalPrimeFour
      (by omega) hfR hHeightAux2 ⟨hSumBoundary, hB'.2⟩ (fun i => weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hc i).1) hSumRowsIndep
  have hSpanEq := mem_span_of_point_expansion hSizeAux (⟨hSumBoundary, hB'.2⟩ : 𝒢'.CompleteDerivationFrame X' L₂ v' u')
  have hBRowsIndep : LinearIndependent ℚ (𝒢'.importedIteratedJumpAckermannBound b F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe hBBoundary hSumBoundary (fun l => (hFBound l).1) (fun i => hSpanEq _) hLiftRowsIndep

  have hLocallyRealizable2 : 𝒢'.Admissible4 a' X' L₂ 2 := hLocalRange L₂ 2 (hWeightStep4 2 (by norm_num)) hLPrimeLe
  have heAux3 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((hSizeAux ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) hLocallyRealizable2 (hFBound l).1 (fun i => hSumBoundary.2 (.inl m) i)).1
  have hEvalEq : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (embedding_mem_and_val ε (hVfMem i l)).2
  have huF : 𝒢.GridBoundary X L u := grid_boundary_comp_injective hHeightAux2.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (embedding_mem_and_val ε ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) hLocalTwo2 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with hPEq
  have hP : (𝒢'.importedIteratedJumpAckermannBound v' F).submatrix id Sum.inl = P * 𝒢.importedIteratedJumpAckermannBound v f := by
    ext (m | m) l
    · simp [hPEq, Matrix.mul_apply, Germ.importedIteratedJumpAckermannBound, hF, hLiftInl, hEvalEq]
    · simp [hPEq, Matrix.mul_apply, Germ.importedIteratedJumpAckermannBound, hF, hnew, hValZero]
  have hPEq2 : (𝒢'.importedIteratedJumpAckermannBound u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.importedIteratedJumpAckermannBound v f + (1 : Matrix β β ℚ) * (𝒢.importedIteratedJumpAckermannBound u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.importedIteratedJumpAckermannBound, hF, (hlift _).2.2, hul]
  have hω : ∀ m, logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun hgEq m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [hPEq, mulVec, dotProduct]
    · have h0 : logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [logDerivPairing, hnew]
      rw [h0, hValZero]
      exact ⟨𝒢'.z.A.zero_mem, by simp [hPEq, mulVec, dotProduct]⟩
  have hRestriction9 := sloped_bound_of_combination F Sum.inl (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP heAux3 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (hNReal y m).1) hNAux
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, logDerivPairing (F ∘ I) γ (b y) = logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ ratioCombinationsInRange R F γ ∧
      ∀ i, 𝒢'.weightedSimplex X' L₂ (γ i) ∧ (placeNorm w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, hRepEq2⟩ := exists_log_minor_inv_mul_vec_bound hPL hB2 hSubsetF _ _ θ _ hx hIndependent4 hθ w
    obtain ⟨γ, hGammaLevel, hGammaSpan, hGammaEq13, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => log_deriv_pairing_eq_of_mem_span2 _ _ _ _ v' (fun m => ?_) (hBasisProperty2 y), hγt,
      fun i => ⟨hGammaLevel i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact hGammaEq13 m
      · simp [logDerivPairing, hnew, hF]
    · have hInvMem : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound v f) I)⁻¹ *ᵥ θ) i :=
        congrFun hGammaSpan i
      rw [hInvMem, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact hRepEq2 i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have hLargeEstimate := hLargeBound 𝒢' a' X' L₂ R channelSide finalCost (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S hLocalPrimeFour hCover
    ⟨by simp; omega, fun i => ⟨weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hImageProp _), (hImageFamily.2 _).2⟩⟩
    (fun i => weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hGSimplex i)) hBBoundary hBRowsIndep hCardLe19 hi₀ hRBound hRestriction9 hper

  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hGOne : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.importedIteratedJumpAckermannBound v' F) (𝒢'.importedIteratedJumpAckermannBound u' F) G :=
    hGEstimate.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.importedIteratedJumpAckermannBound v f) (𝒢.importedIteratedJumpAckermannBound u f)
      (𝒢'.importedIteratedJumpAckermannBound v' F) (𝒢'.importedIteratedJumpAckermannBound u' F) P 0 1 (Equiv.refl β) G G le_rfl hP hPEq2 (by simp) (by rw [hxF]; exact hInitial5)
  have hSpecialization5 := derivation_matrix_eq_val_mul_of_expansion 𝒢' b v' N F hNAux (fun y m => (hNReal y m).1) heAux3
  have hGSq : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.importedIteratedJumpAckermannBound b F) (𝒢'.importedIteratedJumpAckermannBound u' F) G :=
    hGEstimate.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.importedIteratedJumpAckermannBound v' F) (𝒢'.importedIteratedJumpAckermannBound u' F) (𝒢'.importedIteratedJumpAckermannBound b F) (𝒢'.importedIteratedJumpAckermannBound u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using hSpecialization5) (by simp) (by simp) hGOne
  have hσ : Matrix.fromRows (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.importedIteratedJumpAckermannBound (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.importedIteratedJumpAckermannBound b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have hGCube := hGEstimate.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.importedIteratedJumpAckermannBound b F) (𝒢'.importedIteratedJumpAckermannBound u' F)
    (Matrix.fromRows (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.importedIteratedJumpAckermannBound (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.importedIteratedJumpAckermannBound u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact submatrix_eq_selection_mul _ _) (by simp) (by simp) hGSq
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    linearIndependent_sumElim_of_span_eq hbF.1 hSpanAux8 hB'.1.1
  set Φ : (Fin channelSide ⊕ (Fin finalCost ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin channelSide) (Fin finalCost) Unit).symm (Equiv.refl β) with he₁
  have hPhiFactor : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have hPhiAux4 : 𝒢'.GridBoundary X' L₂ Φ := by
    refine ⟨hPhiFactor ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [hBBoundary.2 _ m, hBBoundary.2 _ m, hBBoundary.2 _ m, hSumBoundary.2 (.inr i) m]
  have hPhiRows : 𝒢'.importedIteratedJumpAckermannBound Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.importedIteratedJumpAckermannBound (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.importedIteratedJumpAckermannBound u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have hPhiIndep : LinearIndependent ℚ (𝒢'.importedIteratedJumpAckermannBound Φ F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe hPhiAux4 hSumBoundary (fun l => (hFBound l).1) (fun i => hSpanEq _) hLiftRowsIndep
  rw [hPhiRows] at hPhiIndep
  have hGFourth := hG0 (ι ⊕ Fin n) (Fin channelSide) (Fin finalCost ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.importedIteratedJumpAckermannBound u' F) G _
    (fun l => (hFBound l).2) hPhiIndep hGCube hLargeEstimate
  set hIdentity5 := (Fintype.equivFin ((Fin finalCost ⊕ Unit) ⊕ β)).symm with heAux2
  set u'' : Fin (card ((Fin finalCost ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (hIdentity5 i) with hu''
  have hURows : 𝒢'.importedIteratedJumpAckermannBound u'' F = (Matrix.fromRows (𝒢'.importedIteratedJumpAckermannBound (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.importedIteratedJumpAckermannBound u' F)).submatrix hIdentity5 id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.importedIteratedJumpAckermannBound, Matrix.of_apply]
    generalize hIdentity5 i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := card_eq_of_span_eq hbF.1 hVPrime.1 hSpanAux8
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have hNLeK : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1) ^ 2) ≤ endpointCutWeight a' 10 := by
    have h1 : card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = endpointCutWeight a' 3 := by rw [endpointCutWeight]; ring
      _ ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono_right3 a' (by norm_num)
  have hGAux4 : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.importedIteratedJumpAckermannBound u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine matrix_bound_antitone2 (hGEstimate.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.importedIteratedJumpAckermannBound u'' F) 1 0 1 hIdentity5 _ _ le_rfl (by simp) (by simp [hURows]) (by simp) hGFourth) ?_
    have hc : finalCost + 2 ≤ 2 * r := by simpa using hCardLe19.rank.2
    have hLogSumBound6 : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      hS3.trans (by simpa using mul_le_mul_of_nonneg_left rescaledSupportFiber.2 (by norm_num : (0 : ℝ) ≤ 2))
    have hJBound3 := hIndexJ _ hNLeK
    have := slope_budget_combination (G := G) (Λ := Λ) hr hc ha0 hk hLogSumBound6 (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at hJBound3 ⊢; linarith)
    push_cast at this ⊢
    linarith

  have hAdmissibleSpecialization : 𝒢'.StronglyAdmissible a' X' L₂ (A * L₂) J :=
    (hLocalAux10 a' L₂ (A * L₂) hSPrimeLeA (hALeLPrime.trans hLPrimeLe) (hLNonneg.trans_le hLPrimeLe)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((endpoint_cut_weight_mono_right3 a' (by norm_num)).trans hWeightLeLPrime) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ endpointCutWeight a' 1 := le_endpoint_cut_weight_of_one_le le_rfl
    have h2 : r * R ≤ endpointCutWeight a' 1 * endpointCutWeight a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact hIndexJ _ (h2.trans ((endpoint_cut_weight_add a' 1 1).symm.le.trans (endpoint_cut_weight_mono_right3 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := hPowLe
  have hJNonneg : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (hIndexJ 0 (Nat.zero_le _))
  have hRecursiveStep : 𝒢'.HeightBoundedValues a' X' L₂ J F := by
    refine ⟨hCover, ?_⟩
    rw [Fintype.sum_sum_type]
    refine height_sum_budget_le hJNonneg ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using rescaledSupportFiber.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using hFPrime3 m
  have hDF : LinearIndependent ℚ (𝒢'.importedIteratedJumpAckermannBound 𝒢'.D F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe (basis_derivations_bounded hSizeAux 𝒢' hX') hSumBoundary (fun l => (hFBound l).1)
      (fun i => hSpanEq _) hLiftRowsIndep
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin channelSide)) hIdentity5).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize hIdentity5 z = w
      rcases w with w | w <;> rfl
  have hStepSpec2 : 𝒢'.RankDescentHypotheses a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨hRecursiveStep, hDF, ⟨hΦ₂ ▸ grid_boundary_comp_injective hPhiAux4 e₂ e₂.injective, ?_⟩, hCardLe19.spanLeft⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set hDecomp8 := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), channelSide, card ((Fin finalCost ⊕ Unit) ⊕ β), F ∘ hDecomp8, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using hCardLe19.rank.1, hAdmissibleSpecialization, rankDescent_reindex hDecomp8 hStepSpec2, ?_⟩
  have h1 : 𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) (F ∘ hDecomp8) = (𝒢'.importedIteratedJumpAckermannBound (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id hDecomp8 := rfl
  have h2 : 𝒢'.importedIteratedJumpAckermannBound u'' (F ∘ hDecomp8) = (𝒢'.importedIteratedJumpAckermannBound u'' F).submatrix id hDecomp8 := rfl
  unfold Germ.HasVolumeExcess
  rw [h1, h2]
  exact gap_reindex hGEstimate hDecomp8 hGAux4

end ArithmeticCore.V.AtlasAssembly
