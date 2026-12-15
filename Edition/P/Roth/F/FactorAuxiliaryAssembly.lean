/- Reading edition
Combines local Witt factorization, nonvanishing, and auxiliary construction hypotheses to
assemble the factor system auxiliary polynomial theorem under admissible parameters.
-/

module
public import P.Roth.F.FrobeniusYFactorRelationMembership
public import P.Roth.D.DerivativeIdealToFactorRelations
public import P.Roth.A.AuxiliaryTheoryAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem factor_aux_assembly : factorAuxAssembly := by
  unfold factorAuxAssembly
  intro hCountable hInput4 h6 hDerivationAux hExists6 hBridgeExists _ hSplit4 hY hE hEvalMem n d k r K h e t₀
      ν hd ht₀ _ hA hRBound2 hCount4
  obtain ⟨hn, hν, hPairwise, hh, hKFive, hKCube⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hDNotDvd, hDBound⟩ := hCountable d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hDNotDvd.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_padded_tensor_nonneg F]))
    exact_mod_cast hKCube
  intro x y hx hy hxy hF0 p hp hkp hpAux lam s M τ hLamBound hs hM hMAux4 hτ hTauNonneg hτ1 hτ2
  have hpNotDvdD : ¬ (p : ℤ) ∣ D := fun h' => hpAux (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpAux (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := hDBound p hpNotDvdD
  obtain ⟨α, β, hAlphaBeta, hprim, hind⟩ := hInput4 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hQNonneg, hQ, hNuPos⟩ := hCount4 p α β hprim
  have hS : ∑ l : Fin 2, (binaryDepth n l - 1) ≤ 2 * (n - 1) := by simp [binaryDepth, Fin.sum_univ_two]
  obtain ⟨f, δ, hfNeZero2, hfh, hδ, hProp2⟩ := hExists6 (2 * (n - 1)) e p (by omega)
      (PrimeCoordinates.PrimeFieldClosure p) (Fin 2) (binaryDepth n) Q e
    (fun _ => hn) hS hQNonneg hQ le_rfl
  refine ⟨wittFrobeniusSubstitution p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, hEvalMem p n r h F x y hn hpxy⟩
  refine deriv_ideal_to_factor_relations hBridgeExists hn hfNeZero2 hfh (by omega) hKFive hQ hProp2 (fun I hI => ?_) hTauNonneg hτ1
  refine frobenius_power_aux_mem_relation_ideal hSplit4 hY hE h6 hDerivationAux hn (by omega) hF.1 hAlphaBeta
      hprim hind hQ hNuPos hPairwise (by omega) hRBound2
    ht₀ hLamBound hs hM hMAux4 hτ hTauNonneg hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end ArithmeticCore.Roth2
