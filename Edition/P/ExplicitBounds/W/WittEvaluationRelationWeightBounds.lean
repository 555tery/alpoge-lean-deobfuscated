/- Reading edition
Combines weight preservation under Witt evaluation with coordinate weight estimates to
establish membership in a product of the relation space and a bounded weight space.
-/

import P.ExplicitBounds.W.WittSubstitutionWeightEstimates
import P.ExplicitBounds.W.WittDegreeBoundsForTupleWeights
import P.ExplicitBounds.W.WittHomogeneityAndSubstitution
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

variable {p : ℕ} [Fact p.Prime]
section RingParameters
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem linear_ev_mem_weight_at_most (hL : LinearCombinationWeightSpec) (i : Fin d) (a : Fin (N - 1) → WittVector p
    (PrimeCoordinates.PrimeFieldClosure p))
    {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10 N q t + 1} {γ :
        ℝ} (hP : P ∈ weightAtMost p _
        (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
        (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
        a) P ∈
      weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => importedKappa10 N q t + 1) (fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
      Fin d => importedKappa10 N q t + 1)
    (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) zero_le_one (fun l j hj => mem_weightAtMost_iff.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (PrimeCoordinates.PrimeFieldClosure p) _ (importedKappa10 N q t + 1) (Fin (N -
          1)) a (fun b => (MultiIndexPresentationVariable.y
          b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem fin_cases_one_eq_one {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem exact_weight_ev_mem_relation_mul (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec)
    (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex
        : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10
        N q t + 1) (γ : ℝ)
    (hDetCoeff : (σ i (B (matrixIndex ρ₀)).det).coeff 0 ≠ 0) (hPExactWeight : P ∈ exactWeight p _
        (PrimeCoordinates.PrimeFieldClosure p) 1 γ) (hGammaNonneg7 : 0 ≤
        γ)
    (hγ : γ ≤ importedKappa14 N q d t) (hWCastEq : (W : ℝ) = γ * (p : ℝ) ^ importedKappa10 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (z : CoordinateFamily p (Fin N) S) (x : S),
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1) (fun j => WittVector.teichmuller p x *
          z j) P =
        x ^ W * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1) z P)
    (hCountLower : (importedKappa10 N q t + 1) * importedKappa14 N q d t + importedKappa12 N q d t ≤ cn ρ₀) (hsum : ∑ ρ,
        cn ρ = importedKappa13 N q d t *
        importedKappa12 N q d t) :
    (∏ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i)) ^ importedKappa12 N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P -
      scaledDerivativeSum p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2
          j₁ j₂ (importedKappa10 N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (evaluationWeightBound N q d t) := by
  classical
  have hKappaLeCount : importedKappa12 N q d t ≤ cn ρ₀ := by omega
  have hScaledWLe : (importedKappa10 N q t + 1) * W ≤ p ^ importedKappa10 N q t * (cn ρ₀ - importedKappa12 N q d t) := by
    have h1 : (W : ℝ) ≤ importedKappa14 N q d t * (p : ℝ) ^ importedKappa10 N q t := by
      rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have hWUpper2 : W ≤ importedKappa14 N q d t * p ^ importedKappa10 N q t := by exact_mod_cast h1
    have h2 : (importedKappa10 N q t + 1) * importedKappa14 N q d t ≤ cn ρ₀ - importedKappa12 N q d t := by omega
    calc (importedKappa10 N q t + 1) * W ≤ (importedKappa10 N q t + 1) * (importedKappa14 N q d t * p ^ importedKappa10 N q
           t) := Nat.mul_le_mul_left _ hWUpper2
      _ = p ^ importedKappa10 N q t * ((importedKappa10 N q t + 1) * importedKappa14 N q d t) := by ring
      _ ≤ p ^ importedKappa10 N q t * (cn ρ₀ - importedKappa12 N q d t) := Nat.mul_le_mul_left _ h2
  have hFrobeniusX : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
      (MultiIndexPresentationVariable.f670928 ρ₀, i)) =
      X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ p ^ importedKappa10 N q t :=
          frobeniusLift_X_eq_zero_coord_pow _ _
  have hCnDecomp : p ^ importedKappa10 N q t * cn ρ₀ = (p ^ importedKappa10 N q t * (cn ρ₀ - importedKappa12 N q d t) -
      (importedKappa10 N q t + 1) *
      W) +
      (importedKappa10 N q t + 1) * W + p ^ importedKappa10 N q t * importedKappa12 N q d t := by
    rw [Nat.sub_add_cancel hScaledWLe, ← Nat.mul_add, Nat.sub_add_cancel hKappaLeCount]
  have hsplit : (∏ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
      p)
      (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i)) ^ importedKappa12 N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ (p ^ importedKappa10 N q t *
            (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t +
            1) * W)) *
      ((wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i))) ^ importedKappa12 N q d t *
      (X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ ((importedKappa10 N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, hFrobeniusX, ← pow_mul, ←
        pow_mul, hCnDecomp,
      pow_add, pow_add]
    ring
  have hchain := eval_sum_combination N q d t hF σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ hDetCoeff a P W hWs
  have hRhoBound := scaled_eval_exactWeight hS (matrix_eval_preserves_exactWeight hL (inverseMappedMatrix p N q d σ B i
      (matrixIndex ρ₀)) hPExactWeight)
  have hMulGammaUpper : ((importedKappa10 N q t : ℝ) + 1) * γ ≤ importedKappa22 N q d t u := by
    have h1 : (((importedKappa10 N q t + 1) * importedKappa14 N q d t : ℕ) : ℝ) ≤ importedKappa22 N q d t u := by
        exact_mod_cast kappa10_succ_mul_kappa14_le_kappa22 N q d t u
    push_cast at h1
    nlinarith
  have hCoeffMem : ∀ j, ∀ l < importedKappa10 N q t + 1, (wittCombination p N q d t i ρ₀ a j).coeff l ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1))) := by
    intro j l hl
    have h := linear_family_coeff_weight_bound N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [fin_cases_one_eq_one] at h
  have hE : ∀ j, ∀ l < importedKappa10 N q t + 1, (wittNegCombination p N q d t i ρ₀ a j).coeff l ∈
      exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (importedKappa10 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [wittNegCombination, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [wittNegCombination, Fin.cases_succ]
      exact mem_exactWeight_iff.2 fun a' ha' =>
        (hL p (PrimeCoordinates.PrimeFieldClosure p) _ (importedKappa10 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : MultiIndexRelationIndex N q d (importedKappa5 N t)), i)) l hl a' ha').2
  have hEval : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => importedKappa10 N q t + 1)
      (wittCombination p N q d t i ρ₀ a + compositeCombination p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
        (transformedPolynomial p N q d t σ B i (matrixIndex ρ₀) P) - monomialCorrection p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2
          j₁ j₂ (importedKappa10 N q t + 1)) *
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (1 * (((importedKappa10 N q t : ℝ) + 1) * γ)) :=
    ev_add_sub_linear_mem_relation (transformedPolynomial p N q d t σ B i (matrixIndex ρ₀) P) hRhoBound hMulGammaUpper zero_le_one
      (wittCombination p N q d t i ρ₀ a) (compositeCombination p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
      (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) (wittNegCombination p N q d t i ρ₀
          a) hCoeffMem hE (fun _ => rfl)
  have hExpansion20 : (∏ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i)) ^ importedKappa12 N q d t *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P -
      scaledDerivativeSum p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ (p ^ importedKappa10 N q t *
            (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t +
            1) * W)) *
      ((((wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i))) ^ importedKappa12 N q d t -
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.n' ρ₀, i)) ^
          importedKappa12 N q d t)) *
      (X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ ((importedKappa10 N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t +
          1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
        X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ (p ^ importedKappa10 N q t *
            (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t +
            1) * W)) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.n' ρ₀, i)) ^
          importedKappa12 N q d t) *
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => importedKappa10 N q t + 1)
        (wittCombination p N q d t i ρ₀ a + compositeCombination p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a)
          (transformedPolynomial p N q d t σ B i (matrixIndex ρ₀) P) - monomialCorrection p N q d t σ B
              matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀ a P)
              := by
    rw [hsplit, scaledDerivativeSum, ← hchain]
    ring
  rw [hExpansion20]
  have hWeightEstimate4 := normalized_remaining_exponent hWCastEq hKappaLeCount hScaledWLe
  have hProdEraseRho : (∏ ρ ∈ Finset.univ.erase ρ₀, wittFrobeniusSubstitution p (fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q
      t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ cn ρ) *
      X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ (p ^ importedKappa10 N q t *
          (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t + 1)
          * W) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((importedKappa13 N q d t * importedKappa12 N q d t :
          ℕ) : ℝ) - importedKappa12 N q d t - ((importedKappa10 N q
              t : ℝ) + 1) * γ) := by
    have h1 := prod_pow_mem_weightAtMost2 (K := PrimeCoordinates.PrimeFieldClosure p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.f670928 ρ, i)))
      cn (fun _ => 1) (fun ρ _ => frobeniusLift_X_mem_weightAtMost (importedKappa10 N q t) 1 _)
    have h2 := zero_coord_pow_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin
        d) (importedKappa10 N q t) 1 (MultiIndexPresentationVariable.f670928 ρ₀, i)
      (p ^ importedKappa10 N q t * (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t + 1) * W)
    refine mem_weightAtMost_mono2 (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) = ((importedKappa13 N q d t * importedKappa12 N q d t : ℕ) :
        ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ = ((importedKappa13 N q d t * importedKappa12 N q d t
          : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ importedKappa10 N q t * (cn ρ₀ - importedKappa12 N q d t) - (importedKappa10 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d →
            ℝ) (MultiIndexPresentationVariable.f670928 ρ₀, i) / (p : ℝ) ^ importedKappa10 N q t) =
        (cn ρ₀ : ℝ) - importedKappa12 N q d t - ((importedKappa10 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, hWeightEstimate4]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have hKappaBoundNat := kappa_sum_le_evaluationWeightBound N q d t
  have hKappaBound9 : (importedKappa12 N q d t : ℝ) * (importedKappa13 N q d t + 1) + importedKappa14 N q d t +
      1 ≤ evaluationWeightBound N q d t := by
      exact_mod_cast hKappaBoundNat
  have hOneLeKappa : (1 : ℝ) ≤ importedKappa12 N q d t := by
    have := four_add_four_mul_d_mul_N_le_kappa12 N q d t
    have h4 : 1 ≤ importedKappa12 N q d t := by omega
    exact_mod_cast h4
  have hKappaProductEq : ((importedKappa13 N q d t * importedKappa12 N q d t : ℕ) : ℝ) = (importedKappa13 N q d t :
      ℝ) * importedKappa12 N q d t := by
      push_cast; ring
  refine add_mem ?_ ?_
  · have hx : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
      (MultiIndexPresentationVariable.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 := by
      have h := mul_mem_weightAtMost (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d) (importedKappa10 N q t) 1 (MultiIndexPresentationVariable.f670928 ρ₀, i))
        (frobeniusLift_X_mem_weightAtMost (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
            (importedKappa10 N q t) 1 (MultiIndexPresentationVariable.firstSingleton, i))
      refine mem_weightAtMost_mono2 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.n' ρ₀, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 2 :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; norm_num) (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
              (importedKappa10 N q t) 1 _)
    have hXPowMul : X (zeroCoordIndex N q d t (MultiIndexPresentationVariable.f670928 ρ₀, i)) ^ ((importedKappa10 N q t + 1) * W) *
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
            (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
            a) P ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (((importedKappa10 N q t : ℝ) + 1) * γ + γ) := by
      refine mem_weightAtMost_mono2 (le_of_eq ?_) (mul_mem_weightAtMost (zero_coord_pow_mem_weightAtMost (p :=
          p) (K := PrimeCoordinates.PrimeFieldClosure
          p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d) (importedKappa10 N q t) 1
        (MultiIndexPresentationVariable.f670928 ρ₀, i) ((importedKappa10 N q t + 1) * W)) (linear_ev_mem_weight_at_most N q d t hL i a
            (mem_weightAtMost_of_exact2 hPExactWeight)))
      have hp : (p : ℝ) ^ importedKappa10 N q t ≠ 0 := pow_ne_zero _ (by
          exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, hWCastEq]
      push_cast
      field_simp
    have hrel : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.f670928 ρ₀, i)) *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.firstSingleton, i)) -
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.n' ρ₀, i)) ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (lifted_epsilon_theta_relation_mem N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i ρ₀)
    have h := mul_mem_mul2 (pow_sub_pow_mul_mem (by norm_num) hx hy hXPowMul hrel (importedKappa12 N q d
        t)) hProdEraseRho
    refine mul_mem_mono ?_ h
    nlinarith [hKappaProductEq, hKappaBound9, hγ, hOneLeKappa]
  · have hLiftAux := pow_mem_weight_le (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
      PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d) (importedKappa10 N q t) 1 (MultiIndexPresentationVariable.n' ρ₀, i)) (importedKappa12 N q d t)
    have h := mul_mem_mul2 hEval (mul_mem_weightAtMost hProdEraseRho hLiftAux)
    refine mul_mem_mono ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [hKappaProductEq, hKappaBound9, hγ, hOneLeKappa]
end RingParameters

section main

theorem weight_bound_of_coordinate_lower_bounds {m N : ℕ} {P' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
    Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ exactWeight p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D)
    (hfr : ∀ k, P' ∈ weightAtLeast p _ (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 {k}) L) (hD :
        D ≤ N * L + S0) (hc1 : ∀ k, c k
        ≤ 1) :
    P' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hd : ∀ k, L ≤ indexWeight p (indicatorWeight2 {k}) b := fun k => mem_weightedDegGeOne.1 (hfr k) b hb
  have hSumWeightsEqD : ∑ k, indexWeight p (indicatorWeight2 {k}) b = D := by
    rw [← mem_exactWeight_iff.1 hP' b hb, indexWeight_eq_sum_slot_weights 1 b]
    simp
  rw [indexWeight_eq_sum_slot_weights]
  have hk : ∀ k, (w + c k) * indexWeight p (indicatorWeight2 {k}) b ≤ w * indexWeight p (indicatorWeight2 {k}) b +
      (c k * L + (indexWeight p (indicatorWeight2
      {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumWeightsEqD, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    hSumWeightsEqD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem relation_weight_bound_of_auxiliaries (hL : LinearCombinationWeightSpec) (hS : HomogenizedSlotDegreeSpec)
    (hR : RelationSlotDegreeSpec) (hT :
    ExactWeightHomogeneitySpec)
    (hF : InverseSubstitutionSpec) : WeightedEvaluationReduction := by
  intro N q d t u hN hd p _ hpk R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hDetCoeff c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, energyScaledEvaluation, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, hWCastEq, hWs⟩ := hT p (PrimeCoordinates.PrimeFieldClosure p) N (importedKappa10 N q t) P γ hP
  have hWCastEq := hWCastEq hP0
  have hGammaNonneg7 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← mem_exactWeight_iff.1 hP b hb]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hForallChoices : ∀ f : Fin (importedKappa13 N q d t * importedKappa12 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = importedKappa13 N q d t * importedKappa12 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have hExistsRho : ∀ f : Fin (importedKappa13 N q d t * importedKappa12 N q d t) → Fin d, ∃ ρ,
      (importedKappa10 N q t + 1) * importedKappa14 N q d t + importedKappa12 N q d t ≤ (Finset.univ.filter fun k => f k =
          ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ fiberIndex : Fin d, ((importedKappa10 N q t + 1) * importedKappa14 N q d t + importedKappa12 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [hForallChoices f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        kappa13_mul_kappa12_eq] at h1
    exact lt_irrefl _ h1
  choose ρ₀ hFiberCardLower using hExistsRho
  have he1 := one_le_kappa13 N q t hd
  have heR : (0 : ℝ) < importedKappa13 N q d t := by exact_mod_cast he1
  have hKappaLower : (4 : ℝ) + 4 * d * N ≤ importedKappa12 N q d t := by exact_mod_cast four_add_four_mul_d_mul_N_le_kappa12 N q d t
  have hKappaBoundNat := kappa_sum_le_evaluationWeightBound N q d t
  have hKappaBound9 : (importedKappa12 N q d t : ℝ) * (importedKappa13 N q d t + 1) + importedKappa14 N q d t +
      1 ≤ evaluationWeightBound N q d t := by
      exact_mod_cast hKappaBoundNat
  have hGammaUpper : γ ≤ importedKappa14 N q d t := hγ
  have hKappaCast : (importedKappa14 N q d t : ℝ) = N * (importedKappa9 N q t + importedKappa8 N q) * importedKappa12 N q d t := by
    unfold importedKappa14; push_cast; ring
  refine ⟨∑ f, scaledDerivativeSum p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have affine_height_le_projection_add_const := derivative_sum_weight_bound N q d t hL hR σ B matrixIndex M
        M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((importedKappa10 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num) (by
          norm_num)
      (by norm_num) (fun l => by rw [fin_cases_one_eq_one]; simp) (by norm_num)
      (by
          rw [fin_cases_one_eq_one]; exact mem_weightAtMost_of_exact2 (scaled_eval_exactWeight hS (matrix_eval_preserves_exactWeight hL _
              hP)))
    have h := scaledDerivativeSum_weight_bound N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _ (fun _ =>
        rfl) rfl affine_height_le_projection_add_const (hForallChoices f)
    refine mem_weightAtMost_mono2 ?_ h
    have hKappaLeCount : importedKappa12 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := hFiberCardLower f; omega
    have hScaledWLe : (importedKappa10 N q t + 1) * W ≤ p ^ importedKappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - importedKappa12 N q d t) := by
      have h1 : (W : ℝ) ≤ importedKappa14 N q d t * (p : ℝ) ^ importedKappa10 N q t := by
        rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hWUpper2 : W ≤ importedKappa14 N q d t * p ^ importedKappa10 N q t := by exact_mod_cast h1
      have h2 : (importedKappa10 N q t + 1) * importedKappa14 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - importedKappa12 N q d t := by
        have := hFiberCardLower f; omega
      calc (importedKappa10 N q t + 1) * W ≤ (importedKappa10 N q t + 1) * (importedKappa14 N q d t * p ^ importedKappa10 N q
             t) := Nat.mul_le_mul_left _ hWUpper2
        _ = p ^ importedKappa10 N q t * ((importedKappa10 N q t + 1) * importedKappa14 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hWeightEstimate4 := normalized_remaining_exponent hWCastEq hKappaLeCount hScaledWLe
    have e1 : ((p ^ importedKappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - importedKappa12 N q d t) -
        (importedKappa10 N q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ importedKappa10 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - importedKappa12 N q d t -
          ((importedKappa10 N q t : ℝ) + 1) * γ := by rw [mul_one_div, hWeightEstimate4]
    rw [e1]
    push_cast
    nlinarith [hKappaBound9, hGammaUpper, hGammaNonneg7]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((importedKappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (importedKappa13 N q d t : ℝ)) with hScalarCondition
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ importedKappa11 N q d t := by unfold importedKappa11; omega
      rw [hA]; exact_mod_cast h
    have htMulKappa : t0 * importedKappa13 N q d t = 1 / 2 := by rw [hScalarCondition]; field_simp
    have htPos : 0 < t0 := by rw [hScalarCondition]; positivity
    set weightBound : ℝ := ((importedKappa10 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((importedKappa9 N q t : ℝ) * importedKappa12 N q d t * ∑ k, c (ρ₀ f) k + N * importedKappa8 N q *
          importedKappa12 N q d t) with hBSub
    have hP' := matrix_eval_preserves_exactWeight hL (inverseMappedMatrix p N q d σ B i (matrixIndex (ρ₀ f))) hP
    have hMemWeightAtMost : transformedPolynomial p N q d t σ B i (matrixIndex (ρ₀ f)) P ∈ weightAtMost p _
        (PrimeCoordinates.PrimeFieldClosure p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) weightBound := by
      refine scaled_eval_weightAtMost hS _ ?_
      have hw : (fun k : Fin N => (importedKappa10 N q t : ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c
          (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N
              + 1) → ℝ) k.succ) =
          fun k => ((importedKappa10 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := weight_bound_of_coordinate_lower_bounds (w := ((importedKappa10 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (importedKappa9 N q t : ℝ) * importedKappa12 N q d t) (S0 := N * importedKappa8 N q * importedKappa12 N q d t)
        (fun k => by have := hfr (matrixIndex (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [hKappaCast] at hGammaUpper; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine mem_weightAtMost_mono2 (le_of_eq ?_) h
      rw [hBSub]
      try ring
    have affine_height_le_projection_add_const := derivative_sum_weight_bound N q d t hL hR σ B matrixIndex M
        M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) a P
      (fun x => multiIndexVariableWeight N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) (2 * A + t0
          + 2) 2
      (2 * A + t0 - 2 * d * N) weightBound rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α :=
            ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) hMemWeightAtMost
    have h := scaledDerivativeSum_weight_bound N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) _ W a P (fun x =>
        multiIndexVariableWeight N q d
        t c h' x.1)
      (2 * A + t0) (3 * A - ((importedKappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * importedKappa8 N q) + t0) _ (fun _ =>
          rfl) rfl affine_height_le_projection_add_const (hForallChoices f)
    refine mem_weightAtMost_mono2 ?_ h
    rw [initial_weight_threshold_div_degree N q t u hd h']
    have hKappaLeCount : importedKappa12 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by
        have := hFiberCardLower f; omega
    have hScaledWLe : (importedKappa10 N q t + 1) * W ≤ p ^ importedKappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀
        f).card - importedKappa12 N q d t) := by
      have h1 : (W : ℝ) ≤ importedKappa14 N q d t * (p : ℝ) ^ importedKappa10 N q t := by
        rw [hWCastEq]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have hWUpper2 : W ≤ importedKappa14 N q d t * p ^ importedKappa10 N q t := by exact_mod_cast h1
      have h2 : (importedKappa10 N q t + 1) * importedKappa14 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀
          f).card - importedKappa12 N q d t := by
        have := hFiberCardLower f; omega
      calc (importedKappa10 N q t + 1) * W ≤ (importedKappa10 N q t + 1) * (importedKappa14 N q d t * p ^ importedKappa10 N q
             t) := Nat.mul_le_mul_left _ hWUpper2
        _ = p ^ importedKappa10 N q t * ((importedKappa10 N q t + 1) * importedKappa14 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have hWeightEstimate4 := normalized_remaining_exponent hWCastEq hKappaLeCount hScaledWLe
    have e1 : ((p ^ importedKappa10 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - importedKappa12 N q d t) -
        (importedKappa10 N q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ importedKappa10 N q t) = (((Finset.univ.filter fun k => f k = ρ₀ f).card :
            ℝ) - importedKappa12 N q d t -
          ((importedKappa10 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← hWeightEstimate4]; ring
    rw [e1, hBSub, ← hA]
    push_cast
    have hKappaProductEq : (importedKappa13 N q d t : ℝ) * importedKappa12 N q d t * t0 = importedKappa12 N q d t / 2 := by
      rw [mul_comm (importedKappa13 N q d t : ℝ), mul_assoc, mul_comm (importedKappa13 N q d t : ℝ) t0, htMulKappa]; ring
    linarith [hKappaProductEq, hKappaLower]
  · have hSumLifts : (∑ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.f670928 ρ, i))) ^ (importedKappa13 N q d t * importedKappa12 N q d t) =
        ∑ f : Fin (importedKappa13 N q d t * importedKappa12 N q d t) → Fin d, ∏ ρ, wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
            Fin d => importedKappa10 N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.f670928 ρ,
              i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have hExpansion20 : energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a P - ∑ f,
        scaledDerivativeSum p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂
        i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
            (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t -
          ((∑ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (MultiIndexPresentationVariable.f670928 ρ, i))) ^
            importedKappa13 N q d t * wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
                (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                    1) (PrimeCoordinates.PrimeFieldClosure p)
              (X (MultiIndexPresentationVariable.firstSingleton, i))) ^ importedKappa12 N q d t) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
              (wittRowCombination p N q d t (importedKappa10 N q t + 1)
              i a) P +
        ∑ f : Fin (importedKappa13 N q d t * importedKappa12 N q d t) → Fin d,
          ((∏ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (MultiIndexPresentationVariable.f670928 ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                    (MultiIndexPresentationVariable.firstSingleton, i)) ^
              importedKappa12 N q d t *
            ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
                (wittRowCombination p N q d t (importedKappa10 N q t +
                1) i a) P -
          scaledDerivativeSum p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i (ρ₀ f) (fun ρ => (Finset.univ.filter fun k =>
              f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hSumLifts, energyScaledEvaluation, mul_pow, ← pow_mul]
      ring
    rw [hExpansion20]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => exact_weight_ev_mem_relation_mul N q d t u hL hS hF σ B matrixIndex M
        M₀ shiftCoeff2 j₁ j₂ i
      (ρ₀ f) _ W a P γ (hDetCoeff i (matrixIndex (ρ₀ f))) hP hGammaNonneg7 hγ hWCastEq hWs (hFiberCardLower f) (hForallChoices f))
    have hx : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.energy, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((importedKappa13 N q d t : ℝ) + 1) :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; linarith) (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
              (importedKappa10 N q t) 1 _)
    have hs : ∑ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
        p) (X (MultiIndexPresentationVariable.f670928 ρ, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply]; rfl) (frobeniusLift_X_mem_weightAtMost (p := p) (K :=
          PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
              (importedKappa10 N q t) 1 _)
    have hy : (∑ ρ, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.f670928 ρ, i))) ^ importedKappa13 N q d t *
          wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                  (MultiIndexPresentationVariable.firstSingleton, i)) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((importedKappa13 N q d t : ℝ) + 1) :=
      mem_weightAtMost_mono2 (by simp only [Pi.one_apply, mul_one]; rfl)
        (mul_mem_weightAtMost (pow_mem_weight_le hs (importedKappa13 N q d t)) (frobeniusLift_X_mem_weightAtMost (p :=
            p) (K := PrimeCoordinates.PrimeFieldClosure p)
            (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d) (importedKappa10 N q t) 1
                (MultiIndexPresentationVariable.firstSingleton, i)))
    have h := pow_sub_pow_mul_mem (by positivity) hx hy (linear_ev_mem_weight_at_most N q d t hL i a
        (mem_weightAtMost_of_exact2 hP))
      (lifted_energy_relation_mem N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) (importedKappa12 N q d t)
    refine mul_mem_mono ?_ h
    nlinarith [hKappaBound9, hGammaUpper, hGammaNonneg7]
end main

theorem relation_weight_bound : WeightedEvaluationReduction :=
  relation_weight_bound_of_auxiliaries linearCombination_support_weights twistedVariable_slotDegrees
      relationVariable_slotDegrees exact_weight_homogeneity
      inverse_substitution_eval


end ArithBounds.SubspaceTheorem2
