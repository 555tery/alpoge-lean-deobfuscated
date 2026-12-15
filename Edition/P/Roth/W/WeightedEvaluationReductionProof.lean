/- Reading edition
Combines linear-combination weight bounds, exact-weight relation membership, and
coordinate lower-bound shifting to assemble the weighted evaluation reduction for Witt
coordinate polynomials over residue closures.
-/

module
public import P.Roth.W.WittSlotWeightsAndDerivativeSums
public import P.Roth.W.WittSupportWeightsAndSlotDegrees
public import P.Roth.W.WittCoordinateScalingAndSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

variable {p : ℕ} [Fact p.Prime]
section RingParameters
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem ev_witt_row_combination_weight_at_most (hL : WittLinearCombinationSupportWeight) (i : Fin d) (a : Fin (N - 1) →
    WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1} {γ :
        ℝ} (hP : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) (wittRowCombination p N q d t
        (wittLength N q t + 1) i a) P ∈
      weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  have h := ev_mem_weight_at_most_scale (fun _ : Fin N => wittLength N q t + 1) (fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1)
    (wittRowCombination p N q d t (wittLength N q t + 1) i a) zero_le_one (fun l j hj => mem_weightAtMost_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) (Fin (N - 1)) a (fun b =>
          (VariableIndex2.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem fin_cases_one_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem weighted_eval_mem_relation_space_mul (hL : WittLinearCombinationSupportWeight) (hS : CofactorFamilySlotDegrees)
    (hF : InverseMatrixActionCancellation)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
        Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1) (γ : ℝ)
    (hDetAux4 : (σ i (B (matrixIndex ρ₀)).det).coeff 0 ≠ 0) (hGammaAux6 : P ∈ exactWeight p _
        (PrimeCoordinates.PrimeFieldClosure p) 1 γ) (hGamma : 0 ≤ γ)
    (hγ : γ ≤ degreeProduct N q d t) (hWCastEq : (W : ℝ) = γ * (p : ℝ) ^ wittLength N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (z : CoordinateFamily p (Fin N) S) (x : S),
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) z P)
    (hComparison5 : (wittLength N q t + 1) * degreeProduct N q d t + relationDegree N q d t ≤ cn ρ₀) (hsum : ∑ ρ,
        cn ρ = approxDenominator N q d t * relationDegree N q d t) :
    (∏ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero,
            i)) ^ relationDegree N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P -
      twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (relationMultiplierWeightBound N q d t) := by
  classical
  have hCountBound : relationDegree N q d t ≤ cn ρ₀ := by omega
  have hPowerEstimate : (wittLength N q t + 1) * W ≤ p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) := by
    have h1 : (W : ℝ) ≤ degreeProduct N q d t * (p : ℝ) ^ wittLength N q t := by
      rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have hFirst : W ≤ degreeProduct N q d t * p ^ wittLength N q t := by exact_mod_cast h1
    have h2 : (wittLength N q t + 1) * degreeProduct N q d t ≤ cn ρ₀ - relationDegree N q d t := by omega
    calc (wittLength N q t + 1) * W ≤ (wittLength N q t + 1) * (degreeProduct N q d t * p ^ wittLength N q t) :=
        Nat.mul_le_mul_left _ hFirst
      _ = p ^ wittLength N q t * ((wittLength N q t + 1) * degreeProduct N q d t) := by ring
      _ ≤ p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) := Nat.mul_le_mul_left _ h2
  have hBAux2 : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ₀, i)) =
      X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ p ^ wittLength N q t := frobeniusLift_X6 _ _
  have hExp : p ^ wittLength N q t * cn ρ₀ = (p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W) +
      (wittLength N q t + 1) * W + p ^ wittLength N q t * relationDegree N q d t := by
    rw [Nat.sub_add_cancel hPowerEstimate, ← Nat.mul_add, Nat.sub_add_cancel hCountBound]
  have hsplit : (∏ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero,
            i)) ^ relationDegree N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ (p ^ wittLength N q t * (cn ρ₀ -
            relationDegree N q d t) - (wittLength N q t + 1) * W)) *
      ((wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero,
            i))) ^ relationDegree N q d t *
      (X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ ((wittLength N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, hBAux2, ← pow_mul, ← pow_mul, hExp,
      pow_add, pow_add]
    ring
  have hchain := ev_eq_ev_corrected_inverse_transform N q d t hF σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ hDetAux4 a P W hWs
  have hRhoBound := homogenized_mem_exactWeight hS (matrixAction_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i
      (matrixIndex ρ₀)) hGammaAux6)
  have hMulGammaUpper : ((wittLength N q t : ℝ) + 1) * γ ≤ totalSize N q d t u := by
    have h1 : (((wittLength N q t + 1) * degreeProduct N q d t : ℕ) :
        ℝ) ≤ totalSize N q d t u := by exact_mod_cast depth_mul_degree_le_relation_bound N q d t u
    push_cast at h1
    nlinarith
  have hCoeffMem : ∀ j, ∀ l < wittLength N q t + 1, (linearPresentationFamily p N q d t i ρ₀ a j).coeff l ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1))) := by
    intro j l hl
    have h := expansion_coeff_mem_weightAtMost N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_one_eq_one] at h
  have hE : ∀ j, ∀ l < wittLength N q t + 1, (linearRelationCorrectionFamily p N q d t i ρ₀ a j).coeff l ∈
      exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (wittLength N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [linearRelationCorrectionFamily, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [linearRelationCorrectionFamily, Fin.cases_succ]
      exact mem_exactWeight_iff.2 fun a' ha' =>
        (hL p (PrimeCoordinates.PrimeFieldClosure p) _ (wittLength N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : RelationIndex2 N q d (rankBound2 N t)), i)) l hl a' ha').2
  have hEval : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1)
      (linearPresentationFamily p N q d t i ρ₀ a + evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
          M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
        (inverseMatrixCofactorTransform p N q d t σ B i (matrixIndex ρ₀) P) - linearCorrectionTaylorTerm p N
            q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * (((wittLength N q t : ℝ) + 1) * γ)) :=
    ev_sub_low_weight_sum_mem_relation_mul (inverseMatrixCofactorTransform p N q d t σ B i
        (matrixIndex ρ₀) P) hRhoBound hMulGammaUpper zero_le_one
      (linearPresentationFamily p N q d t i ρ₀ a) (evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
          M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
      (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))
          (linearRelationCorrectionFamily p N q d t i ρ₀ a) hCoeffMem hE (fun _ => rfl)
  have auxiliaryBlockCompatibility : (∏ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero,
            i)) ^ relationDegree N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P -
      twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ (p ^ wittLength N q t * (cn ρ₀ -
            relationDegree N q d t) - (wittLength N q t + 1) * W)) *
      ((((wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero,
            i))) ^ relationDegree N q d t -
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ₀, i)) ^
          relationDegree N q d t)) *
      (X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ ((wittLength N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
        X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ (p ^ wittLength N q t * (cn ρ₀ -
            relationDegree N q d t) - (wittLength N q t + 1) * W)) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ₀, i)) ^
          relationDegree N q d t) *
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => wittLength N q t + 1)
        (linearPresentationFamily p N q d t i ρ₀ a + evaluatedLinearCorrectionFamily p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
          (inverseMatrixCofactorTransform p N q d t σ B i (matrixIndex ρ₀) P) -
              linearCorrectionTaylorTerm p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P) := by
    rw [hsplit, twistedLowWeightExpansion, ← hchain]
    ring
  rw [auxiliaryBlockCompatibility]
  have hkBound5 := natCast_sub_div_pow_eq hWCastEq hCountBound hPowerEstimate
  have hProdWeight2 : (∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i)) ^ cn ρ) *
      X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ (p ^ wittLength N q t * (cn ρ₀ -
          relationDegree N q d t) - (wittLength N q t + 1) * W) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((approxDenominator N q d t * relationDegree N q d t :
          ℕ) : ℝ) - relationDegree N q d t - ((wittLength N q t : ℝ) + 1) * γ) := by
    have h1 := prod_pow_mem_weight_at_most2 (K := PrimeCoordinates.PrimeFieldClosure p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => frobeniusLift_X_mem_weightAtMost (wittLength N q t) 1 _)
    have h2 := X_pow_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
        VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) 1 (VariableIndex2.f670928 ρ₀, i)
      (p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W)
    refine mem_weight_at_most_mono7 (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((approxDenominator N q d t * relationDegree N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((approxDenominator N q d t *
          relationDegree N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ wittLength N q t * (cn ρ₀ - relationDegree N q d t) - (wittLength N q t + 1) * W : ℕ) : ℝ) *
        ((1 : VariableIndex2 N q d (rankBound2 N t) × Fin d → ℝ) (VariableIndex2.f670928 ρ₀, i) / (p : ℝ) ^ wittLength N q t) =
        (cn ρ₀ : ℝ) - relationDegree N q d t - ((wittLength N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hkBound5]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have hKappaBound := stage_degree_le_evaluation_weight_bound N q d t
  have hKappaSum : (relationDegree N q d t : ℝ) * (approxDenominator N q d t + 1) + degreeProduct N q d t +
      1 ≤ relationMultiplierWeightBound N q d t := by exact_mod_cast hKappaBound
  have hOneLeKappa : (1 : ℝ) ≤ relationDegree N q d t := by
    have := four_add_four_mul_dim_le_kappa_twelve N q d t
    have h4 : 1 ≤ relationDegree N q d t := by omega
    exact_mod_cast h4
  have hMulTZeroEqHalf : ((approxDenominator N q d t * relationDegree N q d t : ℕ) : ℝ) = (approxDenominator N q d t :
      ℝ) * relationDegree N q d t := by push_cast; ring
  refine add_mem ?_ ?_
  · have hx : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 := by
      have h := mul_mem_weightAtMost (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
          (wittLength N q t) 1 (VariableIndex2.f670928 ρ₀, i))
        (frobeniusLift_X_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
            VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) 1 (VariableIndex2.oneZero, i))
      refine mem_weight_at_most_mono7 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ₀, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 :=
      mem_weight_at_most_mono7 (by simp only [Pi.one_apply]; norm_num) (frobeniusLift_X_mem_weightAtMost (p :=
          p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
          (wittLength N q t) 1 _)
    have hXPowMul : X (presentationZerothCoord N q d t (VariableIndex2.f670928 ρ₀, i)) ^ ((wittLength N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
            (wittRowCombination p N q d t (wittLength N q t + 1) i a) P ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((wittLength N q t : ℝ) + 1) * γ + γ) := by
      refine mem_weight_at_most_mono7 (le_of_eq ?_) (mul_mem_weightAtMost (X_pow_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d) (wittLength N q t) 1
        (VariableIndex2.f670928 ρ₀, i) ((wittLength N q t + 1) * W)) (ev_witt_row_combination_weight_at_most
            N q d t hL i a (mem_weight_at_most_of_mem_exact_weight hGammaAux6)))
      have hp : (p : ℝ) ^ wittLength N q t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, hWCastEq]
      push_cast
      field_simp
    have hrel : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) -
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.n' ρ₀, i)) ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (frobeniusLift_slot_mem_relationSpace N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀)
    have h := mul_mem_mul_weight_at_most_add2 (pow_sub_pow_mul_mem_mul_weight_at_most (by norm_num) hx hy hXPowMul hrel
        (relationDegree N q d t)) hProdWeight2
    refine mem_mul_weight_at_most_mono3 ?_ h
    nlinarith [hMulTZeroEqHalf, hKappaSum, hγ, hOneLeKappa]
  · have hAddC := pow_mem_weight_le (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
      PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
      (wittLength N q t) 1 (VariableIndex2.n' ρ₀, i)) (relationDegree N q d t)
    have h := mul_mem_mul_weight_at_most_add2 hEval (mul_mem_weightAtMost hProdWeight2 hAddC)
    refine mem_mul_weight_at_most_mono3 ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hMulTZeroEqHalf, hKappaSum, hγ, hOneLeKappa]
end RingParameters

section main

theorem weight_at_most_of_exact_and_slot_bounds {m N : ℕ} {P' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
    Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ weightAtLeast p _ (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 {k}) L) (hD :
        D ≤ N * L + S0) (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ indexWeight p (indicatorWeight2 {k}) b := fun k => mem_weightedDegGeOne.1 (hfr k) b hb
  have hSumWeightsEqD : ∑ k, indexWeight p (indicatorWeight2 {k}) b = D := by
    rw [← mem_exactWeight_iff.1 hP' b hb, indexWeight_eq_sum_indicator 1 b]
    simp
  rw [indexWeight_eq_sum_indicator]
  have hk : ∀ k, (w + c k) * indexWeight p (indicatorWeight2 {k}) b ≤ w * indexWeight p (indicatorWeight2 {k}) b +
      (c k * L + (indexWeight p (indicatorWeight2 {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumWeightsEqD, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    hSumWeightsEqD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem weighted_evaluation_reduction_of_specs (hL : WittLinearCombinationSupportWeight) (hS :
    CofactorFamilySlotDegrees) (hR : WittLinearRelationSupportDegrees) (hT : ExactWeightTeichmullerScaling)
    (hF : InverseMatrixActionCancellation) : BoundedRelationProductMembership := by
  intro N q d t u hN hd p _ hpk R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hDetAux4 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, energyWeightedEvaluation2, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, hWCastEq, hWs⟩ := hT p (PrimeCoordinates.PrimeFieldClosure p) N (wittLength N q t) P γ hP
  have hWCastEq := hWCastEq hP0
  have hGamma : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_exactWeight_iff.1 hP b hb]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hForallChoices : ∀ f : Fin (approxDenominator N q d t * relationDegree N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = approxDenominator N q d t * relationDegree N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hExistsRho : ∀ f : Fin (approxDenominator N q d t * relationDegree N q d t) → Fin d, ∃ ρ,
      (wittLength N q t + 1) * degreeProduct N q d t + relationDegree N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ fiberIndex : Fin d, ((wittLength N q t + 1) * degreeProduct N q d t + relationDegree N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hForallChoices f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, kappa_thirteen_mul_kappa_twelve] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hBoundAux using hExistsRho
  have he1 := one_le_kappa_thirteen N q t hd
  have heR : (0 : ℝ) < approxDenominator N q d t := by exact_mod_cast he1
  have hKappaLower : (4 : ℝ) + 4 * d * N ≤ relationDegree N q d t := by exact_mod_cast four_add_four_mul_dim_le_kappa_twelve N q d t
  have hKappaBound := stage_degree_le_evaluation_weight_bound N q d t
  have hKappaSum : (relationDegree N q d t : ℝ) * (approxDenominator N q d t + 1) + degreeProduct N q d t +
      1 ≤ relationMultiplierWeightBound N q d t := by exact_mod_cast hKappaBound
  have hGammaUpper : γ ≤ degreeProduct N q d t := hγ
  have hKappaCast : (degreeProduct N q d t : ℝ) = N * (exponentScale N q t + logOffset2 N q) * relationDegree N q d t := by
    unfold degreeProduct; push_cast; ring
  refine ⟨∑ f, twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have affine_height_le_projection_add_const := lowWeightExpansion_mem_weightAtMost N q d t hL hR σ B
        matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((wittLength N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) (by norm_num)
      (by norm_num) (fun l => by rw [fin_cases_one_one_eq_one]; simp) (by norm_num)
      (by rw [fin_cases_one_one_eq_one]; exact mem_weight_at_most_of_mem_exact_weight (homogenized_mem_exactWeight hS
          (matrixAction_mem_exactWeight hL _ hP)))
    have h := twistedExpansion_mem_weightAtMost N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl affine_height_le_projection_add_const (hForallChoices f)
    refine mem_weight_at_most_mono7 ?_ h
    have hCountBound : relationDegree N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hBoundAux f; omega
    have hPowerEstimate : (wittLength N q t + 1) * W ≤ p ^ wittLength N q t * ((Finset.univ.filter fun k =>
        f k = ρ₀ f).card - relationDegree N q d t) := by
      have h1 : (W : ℝ) ≤ degreeProduct N q d t * (p : ℝ) ^ wittLength N q t := by
        rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hFirst : W ≤ degreeProduct N q d t * p ^ wittLength N q t := by exact_mod_cast h1
      have h2 : (wittLength N q t + 1) * degreeProduct N q d t ≤ (Finset.univ.filter fun k => f k =
          ρ₀ f).card - relationDegree N q d t := by
        have := hBoundAux f; omega
      calc (wittLength N q t + 1) * W ≤ (wittLength N q t + 1) * (degreeProduct N q d t * p ^ wittLength N q t) :=
          Nat.mul_le_mul_left _ hFirst
        _ = p ^ wittLength N q t * ((wittLength N q t + 1) * degreeProduct N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hkBound5 := natCast_sub_div_pow_eq hWCastEq hCountBound hPowerEstimate
    have e1 : ((p ^ wittLength N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - relationDegree N q d t) -
        (wittLength N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ wittLength N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - relationDegree N q d t -
          ((wittLength N q t : ℝ) + 1) * γ := by rw [mul_one_div, hkBound5]
    rw [e1]
    push_cast
    nlinarith [hKappaSum, hGammaUpper, hGamma]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((heightParam2 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (approxDenominator N q d t : ℝ)) with hScalarCondition
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ heightParam2 N q d t := by unfold heightParam2; omega
      rw [hA]; exact_mod_cast h
    have htMulKappa : t0 * approxDenominator N q d t = 1 / 2 := by rw [hScalarCondition]; field_simp
    have htPos : 0 < t0 := by rw [hScalarCondition]; positivity
    set weightBound : ℝ := ((wittLength N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((exponentScale N q t : ℝ) * relationDegree N q d t * ∑ k, c (ρ₀ f) k + N * logOffset2 N q * relationDegree N q d t) with hBSub
    have hP' := matrixAction_mem_exactWeight hL (inverseMappedMatrix p N q d σ B i (matrixIndex (ρ₀ f))) hP
    have hMemWeightAtMost : inverseMatrixCofactorTransform p N q d t σ B i (matrixIndex (ρ₀ f)) P ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) weightBound := by
      refine homogenized_mem_weightAtMost hS _ ?_
      have hw : (fun k : Fin N => (wittLength N q t : ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) k.succ) =
          fun k => ((wittLength N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := weight_at_most_of_exact_and_slot_bounds (w := ((wittLength N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (exponentScale N q t : ℝ) * relationDegree N q d t) (S0 := N * logOffset2 N q * relationDegree N q d t)
        (fun k => by have := hfr (matrixIndex (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [hKappaCast] at hGammaUpper; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_weight_at_most_mono7 (le_of_eq ?_) h
      rw [hBSub]
      try ring
    have affine_height_le_projection_add_const := lowWeightExpansion_mem_weightAtMost N q d t hL hR σ B
        matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P
      (fun x => variableWeightBound N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) weightBound rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hMemWeightAtMost
    have h := twistedExpansion_mem_weightAtMost N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P (fun x =>
        variableWeightBound N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((exponentScale N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * logOffset2 N q) + t0) _ (fun _ =>
          rfl) rfl affine_height_le_projection_add_const (hForallChoices f)
    refine mem_weight_at_most_mono7 ?_ h
    rw [stage_weight_bound_zero_div_dim N q t u hd h']
    have hCountBound : relationDegree N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := hBoundAux f; omega
    have hPowerEstimate : (wittLength N q t + 1) * W ≤ p ^ wittLength N q t * ((Finset.univ.filter fun k =>
        f k = ρ₀ f).card - relationDegree N q d t) := by
      have h1 : (W : ℝ) ≤ degreeProduct N q d t * (p : ℝ) ^ wittLength N q t := by
        rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hFirst : W ≤ degreeProduct N q d t * p ^ wittLength N q t := by exact_mod_cast h1
      have h2 : (wittLength N q t + 1) * degreeProduct N q d t ≤ (Finset.univ.filter fun k => f k =
          ρ₀ f).card - relationDegree N q d t := by
        have := hBoundAux f; omega
      calc (wittLength N q t + 1) * W ≤ (wittLength N q t + 1) * (degreeProduct N q d t * p ^ wittLength N q t) :=
          Nat.mul_le_mul_left _ hFirst
        _ = p ^ wittLength N q t * ((wittLength N q t + 1) * degreeProduct N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hkBound5 := natCast_sub_div_pow_eq hWCastEq hCountBound hPowerEstimate
    have e1 : ((p ^ wittLength N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - relationDegree N q d t) -
        (wittLength N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ wittLength N q t) = (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - relationDegree N q d t -
          ((wittLength N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← hkBound5]; ring
    rw [e1, hBSub, ← hA]
    push_cast
    have hMulTZeroEqHalf : (approxDenominator N q d t : ℝ) * relationDegree N q d t * t0 = relationDegree N q d t / 2 := by
      rw [mul_comm (approxDenominator N q d t : ℝ), mul_assoc, mul_comm (approxDenominator N q d t : ℝ) t0, htMulKappa]; ring
    linarith [hMulTZeroEqHalf, hKappaLower]
  · have hSumLifts : (∑ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.f670928 ρ, i))) ^ (approxDenominator N q d t * relationDegree N q d t) =
        ∑ f : Fin (approxDenominator N q d t * relationDegree N q d t) → Fin d, ∏ ρ, wittFrobeniusSubstitution p (fun _ :
            VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have auxiliaryBlockCompatibility : energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a P - ∑ f,
        twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
            i)) ^ relationDegree N q d t -
          ((∑ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i))) ^
            approxDenominator N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (VariableIndex2.oneZero, i))) ^ relationDegree N q d t) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
              (wittRowCombination p N q d t (wittLength N q t + 1) i a) P +
        ∑ f : Fin (approxDenominator N q d t * relationDegree N q d t) → Fin d,
          ((∏ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (VariableIndex2.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) ^
              relationDegree N q d t *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
                (wittRowCombination p N q d t (wittLength N q t + 1) i a) P -
          twistedLowWeightExpansion p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) (fun ρ =>
              (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hSumLifts, energyWeightedEvaluation2, mul_pow, ← pow_mul]
      ring
    rw [auxiliaryBlockCompatibility]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => weighted_eval_mem_relation_space_mul N q d t u hL hS hF
        σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i
      (ρ₀ f) _ W a P γ (hDetAux4 i (matrixIndex (ρ₀ f))) hP hGamma hγ hWCastEq hWs (hBoundAux f) (hForallChoices f))
    have hx : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((approxDenominator N q d t : ℝ) + 1) :=
      mem_weight_at_most_mono7 (by simp only [Pi.one_apply]; linarith) (frobeniusLift_X_mem_weightAtMost (p :=
          p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
          (wittLength N q t) 1 _)
    have hs : ∑ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.f670928 ρ, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      mem_weight_at_most_mono7 (by simp only [Pi.one_apply]; rfl) (frobeniusLift_X_mem_weightAtMost (p :=
          p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
          (wittLength N q t) 1 _)
    have hy : (∑ ρ, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.f670928 ρ, i))) ^ approxDenominator N q d t *
          wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneZero, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((approxDenominator N q d t : ℝ) + 1) :=
      mem_weight_at_most_mono7 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_weightAtMost (pow_mem_weight_le hs (approxDenominator N q d t)) (frobeniusLift_X_mem_weightAtMost (p :=
            p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι := VariableIndex2 N q d (rankBound2 N t) × Fin d)
            (wittLength N q t) 1 (VariableIndex2.oneZero, i)))
    have h := pow_sub_pow_mul_mem_mul_weight_at_most (by positivity) hx hy (ev_witt_row_combination_weight_at_most
        N q d t hL i a (mem_weight_at_most_of_mem_exact_weight hP))
      (frobeniusLift_mem_relationSpace N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) (relationDegree N q d t)
    refine mem_mul_weight_at_most_mono3 ?_ h
    nlinarith [hKappaSum, hGammaUpper, hGamma]
end main

theorem weighted_evaluation_reduction2 : BoundedRelationProductMembership :=
  weighted_evaluation_reduction_of_specs linear_combination_weight_spec homogenized_slot_degree_spec
      relation_slot_degree_spec exact_weight_homogeneity inverse_substitution_spec


end ArithmeticCore.Roth2.Subspace2
