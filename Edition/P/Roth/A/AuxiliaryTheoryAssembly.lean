/- Reading edition
Combines squarefree reduction, Frobenius certificates, dimension counting and related
hypotheses to produce the auxiliary polynomial conclusion for given depth and weight
parameters.
-/

module
public import P.Roth.W.WittRelationIdealAssemblyLemma
public import P.Roth.T.ThreeVariableDerivativeIdealStep

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_padded_tensor_nonneg (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (binaryCoeffNorm F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [binaryCoeffNorm, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem aux_construction_main : BinaryAuxiliaryAssembly := by
  unfold BinaryAuxiliaryAssembly
  intro hCountable hInput hDepthExpLower hDerivationAux hExists hBridgeExists hSplit hEvalMem n d k K h e t₀ ν κ hd hκ hA hCount
  obtain ⟨hn, ht₀, hPairwise, hh, hKFive, hKCube⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hDNotDvd, hDBound⟩ := hCountable d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hDNotDvd.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_padded_tensor_nonneg F]))
    exact_mod_cast hKCube
  intro x y hx hy hxy hF0 p hp hkp hpAux lam s τ hLamBound hs hsNonneg hTauNonneg3 hτ1 hTauLeOne hτ2 hTauUpper
  have hpNotDvdD : ¬ (p : ℤ) ∣ D := fun h' => hpAux (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpAux (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := hDBound p hpNotDvdD
  obtain ⟨α, β, hAlphaBeta, hprim, hind⟩ := hInput p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hQNonneg, hQ, hNuPos⟩ := hCount p α β hprim
  have hS : ∑ l : Fin 2, (binaryDepth n l - 1) ≤ 2 * (n - 1) := by simp [binaryDepth, Fin.sum_univ_two]
  obtain ⟨f, δ, hfNeZero2, hfh, hδ, hProp2⟩ := hExists (2 * (n - 1)) e p (by omega) (PrimeCoordinates.PrimeFieldClosure p)
      (Fin 2) (binaryDepth n) Q e
    (fun _ => hn) hS hQNonneg hQ le_rfl
  refine ⟨wittFrobeniusSubstitution p _ _ (X 0 * X 1) ^ (2 * h), ?_, hEvalMem p n h F x y hn hpxy⟩
  refine binary_constraint_bound_of_bezout hBridgeExists hn hfNeZero2 hfh (by omega) hKFive hQ hProp2 (fun I hI =>
      ?_) hTauNonneg3 hTauLeOne
  refine exists_binary_relation_space_reduction hSplit hDepthExpLower hDerivationAux hn
      (by omega) hF.1 hAlphaBeta hprim hind hQ hNuPos hPairwise (by omega) hκ hLamBound hs
    hsNonneg hTauNonneg3 hτ1 hTauLeOne hτ2 hTauUpper I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end ArithmeticCore.Roth2
