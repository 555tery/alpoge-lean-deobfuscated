/- Reading edition
Combines a nonzero auxiliary polynomial with prescribed coordinate weights, evaluation
reductions and divisibility hypotheses to establish the binary form product reduction.
-/

import P.ExplicitBounds.L.LiftedMinorRelationsAndProductWeights

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WittWeightEstimates

private theorem exists_auxiliary_polynomial_exact_weight (hAux24 : ExactWeightPolynomialExistence) {N q :
    ℕ} (d t : ℕ) (hN : 2 ≤ N) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (matrix2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)) :
    ∃ (P₀ : CoordPolynomial K fun _ : Fin N => wittOrder N q t + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ exactWeight p _ K 1 γ ∧ γ ≤
        baseWeightBound N q d t ∧ ∀ f i,
      ev K _ (matrixActionFamily p K (wittOrder N q t) N (matrix2 f)) P₀ ∈ weightAtLeast p _ K (indicatorWeight2 {i})
          ((importedKappa9 N q t + 1) * initialExponent N q d t) := by
  have hSizeNonneg2 : (0 : ℝ) ≤ initialExponent N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ wittOrder N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ substitutionPower N q t := Nat.cast_nonneg _
  have hKappaTwelveBound : (4 * wittOrder N q t + 4) * (wittOrder N q t + 1) * (substitutionPower N q t + 1) ≤
      initialExponent N q d t := by
    unfold initialExponent; omega
  have hTm : ((4 * wittOrder N q t + 4) * (wittOrder N q t + 1) * (substitutionPower N q t + 1) : ℝ) ≤ initialExponent N q d t := by
    exact_mod_cast hKappaTwelveBound
  have hb : 8 * (q + 1) * N ≤ 2 ^ importedKappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hX : 16 ≤ orderScale N t := by unfold orderScale; nlinarith
  have hm : wittOrder N q t + 1 = orderScale N t ^ 2 * (2 * importedKappa6 N q) :=
    Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (by unfold importedKappa6; omega))
  have hSixteenLeX : (16 : ℝ) ≤ orderScale N t := by exact_mod_cast hX
  have hx : (0 : ℝ) < 1 - 1 / orderScale N t := sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have hKappaNonneg : (0 : ℝ) ≤ importedKappa9 N q t := Nat.cast_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (wittOrder N q t + 1) * (1 - 1 / orderScale N t) * θ =
      (importedKappa9 N q t + 1) * initialExponent N q d t :=
    ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have hEightNLeTheta : 8 * (N : ℝ) ≤ θ := by
    have h₁ : (N : ℝ) * 2 ≤ substitutionPower N q t := by
      have : 48 * N ≤ substitutionPower N q t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_right _ t.succ_pos)
      exact_mod_cast (by omega : N * 2 ≤ substitutionPower N q t)
    refine le_of_mul_le_mul_left ?_ (show 0 <
        (wittOrder N q t + 1 : ℝ) * (1 - 1 / orderScale N t) by positivity)
    calc _ ≤ (wittOrder N q t + 1 : ℝ) * 1 * ((4 * wittOrder N q t + 4) * (substitutionPower N q t + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (by nlinarith only [h₁, hm0, hr0]) (by positivity) (by positivity)
      _ ≤ _ := by rw [hθ]; linarith only [mul_nonneg hKappaNonneg hSizeNonneg2, hTm]
  obtain ⟨P₀, γ, h₀, h₁, h₂, h₃⟩ := hAux24 p K N q (importedKappa6 N q) (orderScale N t) (wittOrder N q t) θ matrix2
      (by omega) hb hX hm hEightNLeTheta
  refine ⟨P₀, γ, h₀, h₁, h₂.trans (le_of_mul_le_mul_left ?_ hx), hθ ▸ h₃⟩
  have hs : 8 ≤ importedKappa8 N q := by unfold importedKappa8 importedKappa7; omega
  have key : (importedKappa9 N q t + 1) * (orderScale N t + 2) + (importedKappa9 N q t + importedKappa8 N q) ≤
      (importedKappa9 N q t + importedKappa8 N q) * orderScale N t := by
    have y2 : 2 ≤ N * (t + 1) := hN.trans (Nat.le_mul_of_pos_right _ t.succ_pos)
    rw [importedKappa9, orderScale, mul_assoc 64, mul_right_comm _ (importedKappa8 N q), mul_assoc 16]
    generalize N * (t + 1) = y at y2
    nlinarith only [Nat.mul_le_mul_left y hs, Nat.mul_le_mul_right (importedKappa8 N q) y2, hs]
  have hScaledKappaLe : ((importedKappa9 N q t : ℝ) + 1) * (1 + 2 / orderScale N t) ≤
      (1 - 1 / orderScale N t) * (importedKappa9 N q t + importedKappa8 N q) := by
    have : ((importedKappa9 N q t : ℝ) + 1) * (orderScale N t + 2) + (importedKappa9 N q t + importedKappa8 N q) ≤
        (importedKappa9 N q t + importedKappa8 N q) * orderScale N t := by
      exact_mod_cast key
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < orderScale N t by linarith)
    field_simp
    linarith
  calc _ = N * (1 + 2 / orderScale N t) * ((wittOrder N q t + 1) * (1 - 1 / orderScale N t) * θ) := by ring
    _ = N * initialExponent N q d t * ((importedKappa9 N q t + 1) * (1 + 2 / orderScale N t)) := by rw [hθ]; ring
    _ ≤ N * initialExponent N q d t * ((1 - 1 / orderScale N t) * (importedKappa9 N q t + importedKappa8 N q)) :=
        mul_le_mul_of_nonneg_left hScaledKappaLe (by positivity)
    _ = _ := by simp only [baseWeightBound]; push_cast; ring

theorem binary_form_reduction_assembly : BinaryFormReductionAssembly := by
  intro hAux24 chart hRefinement hBridgeExists hBridgeData hBridgeBound hDiv
  intro N q d t u hN hd p _ hp R _ σ B rho M M₀ hMZeroBound j₁ j₂ hJ hj hM hMBound hMLower c h' hc hh'
  classical
  obtain ⟨n1, hTotalDegreeBound, sampleDegrees, hSampleBound, hNKappaNonneg, hKLower, hKUpper⟩ :=
      auxiliary_degree_and_weight_bounds (N := N) (q := q) (d := d) (t := t)
      (u := u) hN hd
  have hSizeNonneg2 : (0 : ℝ) ≤ initialExponent N q d t := Nat.cast_nonneg _
  have hKappaTwelveBound : (4 * wittOrder N q t + 4) * (wittOrder N q t + 1) * (substitutionPower N q t + 1) ≤
      initialExponent N q d t := by
    unfold initialExponent; omega
  have hFourNDLe : (4 * wittOrder N q t + 4 : ℝ) ≤ initialExponent N q d t := by
    have h1 : 4 * wittOrder N q t + 4 ≤ (4 * wittOrder N q t + 4) * ((wittOrder N q t + 1) * (substitutionPower N q t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hKappaTwelveBound
  choose P0 γ hP0Ne hDegree8 hds hRefinementAux using fun i : Fin d =>
    exists_auxiliary_polynomial_exact_weight hAux24 d t hN p (PrimeCoordinates.PrimeFieldClosure p) (inverseWittMatrix p N q d σ B i)
  have hWeightNonneg : ∀ I : WittMultiIndex fun _ : Fin N => wittOrder N q t + 1, 0 ≤ indexWeight p 1 I :=
    fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : WittMultiIndex fun _ : Fin N => wittOrder N q t + 1), indexWeight p 1 I ≤
      4 * (wittOrder N q t : ℝ) + 3 → ∀ j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
          (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t) N (inverseWittMatrix p N q d σ B i f))
          (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈ weightAtLeast p (fun _ : Fin N =>
              wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (indicatorWeight2 {j})
        (importedKappa9 N q t * initialExponent N q d t + 1) := by
    intro i f I hI j
    exact mem_weight_at_least_of_le (hRefinement p (PrimeCoordinates.PrimeFieldClosure p) N _ _ (P0 i) _ _
        (inverse_witt_det_coeff_zero_ne_zero σ B i f (hMLower i f))
        (hRefinementAux i f) I hI j) (by linarith)
  have hWeightBound : ∀ i (I : WittMultiIndex fun _ : Fin N => wittOrder N q t + 1)
      (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      indexWeight p 1 I ≤ 4 * (wittOrder N q t : ℝ) + 3 →
      (∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1,
          R' ∈ weightAtMost p _ _ 1 (localWeightBudget N q d t) ∧
        R' ∈ weightAtMost p _ _ (fun x => variableWeight N q d t c h' x.1) (nullWeightThreshold N q d t u h' 0 / d) ∧
        energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I
            (P0 i)) - R' ∈ relationSpace p
            (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B rho M M₀ hMZeroBound j₁ j₂ (wittOrder N q t + 1)) *
              weightAtMost p _ _ 1 (localWeightBudget N q d t)) ∧
      energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
            (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.squareInterp, i)) ^ initialExponent N q d t} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B rho M M₀ hMZeroBound j₁ j₂ (wittOrder N q t + 1))) *
              weightAtMost p _ _ 1 (localWeightBudget N q d t) ∧
      energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        weightAtMost p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
                (initialExponent N q d t + (baseWeightBound N q d t : ℝ)) := by
    intro i I a hI
    have hWeightLe := diff_mem_weight_eq I (hDegree8 i)
    have hγ' : γ i - indexWeight p 1 I ≤ baseWeightBound N q d t := by linarith [hds i, hWeightNonneg I]
    exact ⟨hBridgeBound N q d t u hN hd p hp R σ B rho M M₀ hMZeroBound j₁ j₂ hMLower c h' hc hh' i a _ _ hWeightLe hγ'
        (fun f j => mem_weight_at_least_of_le (hframe i f I hI j) (le_add_of_nonneg_right zero_le_one)),
      hDiv chart hRefinement N q d t u hN hd p hp R σ B rho M M₀ hMZeroBound j₁ j₂ hM hMLower i a _ _ hWeightLe hγ'
        (fun f j => hframe i f I hI j),
      mem_weight_at_most_of_le2 (auxiliary_eval_weight_bound i a hWeightLe) (by linarith [hWeightNonneg I])⟩
  choose R' hR1 hRHeight hRSpec8 using fun i I a hI => (hWeightBound i I a hI).1
  have hDegreeMulLe : (d : ℝ) * localWeightBudget N q d t ≤ complexityBound N q d t u := by exact_mod_cast n1
  have hDegreeSumMulLe : (d : ℝ) * (initialExponent N q d t + localWeightBudget N q d t) ≤
      complexityBound N q d t u := by exact_mod_cast hTotalDegreeBound
  have hChoiceSpec : ∀ ch : Fin d → (WittMultiIndex (fun _ : Fin N => wittOrder N q t + 1) ×
      (Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      (∀ i, indexWeight p 1 (ch i).1 ≤ 4 * (wittOrder N q t : ℝ) + 3) →
      ∏ i, energyWeightedEvaluation p N q d t (wittOrder N q t + 1) i (ch i).2 (D p (PrimeCoordinates.PrimeFieldClosure p)
          (ch i).1 (P0 i)) ∈
        (auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
            (auxiliaryRelations N q d t R B rho M M₀ hMZeroBound j₁ j₂)
          (variableWeight N q d t c h') (nullWeightThreshold N q d t u h') (nullExponent N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
              (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B rho M M₀ hMZeroBound j₁ j₂ (wittOrder N q t + 1))) * weightAtMost p
          (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
              (d * (initialExponent N q d t + (baseWeightBound N q d t : ℝ) + localWeightBudget N q d t)) := by
    intro ch hch
    exact product_relation_weight_bound hd σ B rho M M₀ hMZeroBound j₁ j₂ c h' (Nat.cast_nonneg _) hDegreeMulLe hDegreeSumMulLe _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hRHeight _ _ _ _)
      (fun i => hRSpec8 _ _ _ _) (fun i => (hWeightBound i _ _ (hch i)).2.1)
          (fun i => (hWeightBound i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((PresentationVariable.y x.1 x.2 : PresentationVariable N q d), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [PresentationVariable.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hHSpec⟩ := exists_forms_with_prod_weight_bound (p := p)
      (dep := (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)) (K := (PrimeCoordinates.PrimeFieldClosure p))
          (auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
              (auxiliaryRelations N q d t R B rho M M₀ hMZeroBound j₁ j₂)
          (variableWeight N q d t c h') (nullWeightThreshold N q d t u h') (nullExponent N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
              (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B rho M M₀ hMZeroBound j₁ j₂ (wittOrder N q t + 1)))
    (fun ch : WittMultiIndex (fun _ : Fin N => wittOrder N q t + 1) × (Fin (N - 1) →
        WittVector p (PrimeCoordinates.PrimeFieldClosure p)) =>
      indexWeight p 1 ch.1 ≤ 4 * (wittOrder N q t : ℝ) + 3)
    (fun i => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.energy, i)) ^ initialExponent N q d t)
    (fun i ch => ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
        (wittLinearCombination p N q d (wittOrder N q t + 1) i ch.2)
      (D p (PrimeCoordinates.PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ stageIncrement N q d t})
    (fun i h => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
            PresentationVariable N q d), i)) j₁,
            signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((PresentationVariable.y b j' :
                PresentationVariable N q d), i)) j₂] h))
    (δ₀ := d * (initialExponent N q d t + (baseWeightBound N q d t : ℝ) + localWeightBudget N q d t))
        (b := finalWeightBound N (wittOrder N q t) (baseWeightBound N q d t))
    (fun ch hch => hChoiceSpec ch hch)
        ⟨(0, 0), by
            simp only [indexWeight, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index,
                map_zero]; positivity⟩
    (fun i hiMem hNN => by
      obtain ⟨hb, hBridgeAux, hbNeZero, hBridge, hbUpper, hbSpec⟩ :=
          hBridgeExists p (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable N q d × Fin d) N (wittOrder N q t)
        (baseWeightBound N q d t) (fun b j => ((PresentationVariable.y b j : PresentationVariable N q d), i)) hN (hinj i)
        (lt_of_le_of_lt hNKappaNonneg hp) (P0 i) (γ i) (hP0Ne i) (hDegree8 i) (hds i) hiMem
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hbNeZero, hBridgeAux, hBridge, hbUpper⟩, hbSpec⟩)
  choose δ hDegree9 hHeight13 using fun i => (hG i).2
  refine ⟨fun i => shearBinaryForm (hMZeroBound : (PrimeCoordinates.PrimeFieldClosure p)) (h i), δ,
    fun i => ⟨shear_binary_form_ne_zero _ (hG i).1, shear_binary_form_homogeneous _ (hDegree9 i), hHeight13 i⟩, ?_⟩
  have key := product_weight_at_most_max hN σ B rho M M₀ hMZeroBound j₁ j₂ c h' hBridgeData hKUpper h δ hDegree9 hHeight13 hHSpec
  refine relax_mul_weight_bound _ key ?_
  have hn3 : ((d * (initialExponent N q d t + baseWeightBound N q d t + localWeightBudget N q d t) + d *
      finalWeightBound N (wittOrder N q t)
      (baseWeightBound N q d t) +
      d * stageIncrement N q d t : ℕ) : ℝ) ≤ halfWeightBudget N q d t u := by exact_mod_cast sampleDegrees
  have hCountBound : ((d * ((N + 1) * stageIncrement N q d t) + d * (initialExponent N q d t + stageIncrement N q d t) : ℕ) : ℝ) ≤
      halfWeightBudget N q d t u := by
    exact_mod_cast hSampleBound
  push_cast at hn3 hCountBound
  exact max_le (by linarith) (by linarith)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
