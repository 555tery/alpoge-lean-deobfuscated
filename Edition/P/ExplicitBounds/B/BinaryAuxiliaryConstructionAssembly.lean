/- Reading edition
Combines lifting, factorization, elimination, and evaluation hypotheses to establish the
binary auxiliary construction under the prescribed numerical conditions.
-/

import P.ExplicitBounds.R.ReductionStepForDerivedAuxiliary
import P.ExplicitBounds.M.MonomialPowerReductionViaFrobenius

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_coefficient_sum_nonneg (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (binaryPolyCoeffL1Norm F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [binaryPolyCoeffL1Norm, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
        (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem binary_auxiliary_of_component_bounds : assemblyStatement := by
  unfold assemblyStatement
  intro hCountable hInput hDepthExpLower hDerivationAux hExists hBridgeExists hSplit hEvalMem n d k K h e t₀ ν κ hd hκ hA hCount
  obtain ⟨hn, ht₀, hPairwise, hh, hKFive, hKCube⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hDNotDvd, hDBound⟩ := hCountable d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hDNotDvd.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_coefficient_sum_nonneg F]))
    exact_mod_cast hKCube
  intro x y hx hy hxy hF0 p hp hkp hpAux lam s τ hLamBound hs hsNonneg hTauNonneg3 hτ1 hTauLeOne hτ2 hTauUpper
  have hpNotDvdD : ¬ (p : ℤ) ∣ D := fun h' => hpAux (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpAux (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := hDBound p hpNotDvdD
  obtain ⟨α, β, hAlphaBeta, hprim, hind⟩ := hInput p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hQNonneg, hQ, hQBound⟩ := hCount p α β hprim
  obtain ⟨f, δ, hfDegree, hfh, hδ, hProp⟩ := hExists n e p hn (by omega) (PrimeCoordinates.PrimeFieldClosure p) Q e hQNonneg hQ le_rfl
  refine ⟨wittFrobeniusSubstitution p _ _ (X 0 * X 1) ^ (2 * h), ?_, hEvalMem p n h F x y hn hpxy⟩
  refine frobenius_monomial_power_reduction hBridgeExists hn hfDegree hfh (by omega) hKFive hQ hProp (fun I hI =>
      ?_) hTauNonneg3 hTauLeOne
  refine derived_aux_reduction_step hSplit hDepthExpLower hDerivationAux hn (by omega) hF.1 hAlphaBeta hprim hind hQ hQBound hPairwise
      (by omega) hκ hLamBound hs
    hsNonneg hTauNonneg3 hτ1 hTauLeOne hτ2 hTauUpper I ?_
  have h4 : (t₀ : ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith

end ArithBounds.RothTheorem2
