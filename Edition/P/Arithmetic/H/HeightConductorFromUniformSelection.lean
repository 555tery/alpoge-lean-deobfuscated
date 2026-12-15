/- Reading edition
Derives a height–conductor bound from a uniform selection bound, treating degree zero
separately from positive degrees.
-/

import P.Arithmetic.T.TowerBoundReductionStatements
import P.Arithmetic.A.AuxiliaryPolynomialGrowthCertificates
import P.Arithmetic.H.HeightEliminationNullMembership
import P.Arithmetic.E.ExplicitHeightEliminationFactorization
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly

namespace ArithmeticCore.TowerConstants2
open E HeightElimination

theorem primeSelectionToHeightReduction_holds : PrimeSelectionToHeightReduction := by
  intro B hB d t
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  refine exists_pow_eval_lower_bound F.auxParamThreshold F.factorization_statement2 A.null_membership_statement
      LocalCertificateExistence.mul_integer_log_height_zero_le2 _ _ d t _ _ hd
      (LocalCertificateExistence.explicit_growth_certificate_family (certificateScaleIndex
      LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 LocalCertificateExistence.mul_integer_log_height_zero_le2
      (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)
      (LocalCertificateExistence.basePowerFourBound (certificateScaleIndex
      LocalCertificateExistence.mul_integer_log_height_zero_le2 d t))
    (LocalCertificateExistence.auxiliaryDegreeBound (certificateScaleIndex
        LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) hd (two_le_deg_param d t)
  have hcard : Fintype.card (AuxVar2 (exponentR d t)) = 17 + 3 * exponentR d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ rectangleParameter d t := fun c hc =>
    le_trans (Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))) (le_max_left _ _)
  show NumberFieldPrimeSelectionBound d (AuxVar2 (exponentR d t)) (Fin 7) (LocalCertificateExistence.basePowerFourBound
      (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t) + 1) (d + 1)
    (requiredDegree d (exponentR d t) LocalCertificateExistence.mul_integer_log_height_zero_le2
        (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)
        (LocalCertificateExistence.basePowerFourBound (certificateScaleIndex
        LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) (LocalCertificateExistence.auxiliaryDegreeBound
        (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)))
    (B (rectangleParameter d t) (importedBlockSize (requiredDegree d
        (exponentR d t) LocalCertificateExistence.mul_integer_log_height_zero_le2 (certificateScaleIndex
        LocalCertificateExistence.mul_integer_log_height_zero_le2 d t) (LocalCertificateExistence.basePowerFourBound
        (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t))
      (LocalCertificateExistence.auxiliaryDegreeBound (certificateScaleIndex
          LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)))))
    ((B (rectangleParameter d t) (importedBlockSize (requiredDegree d
        (exponentR d t) LocalCertificateExistence.mul_integer_log_height_zero_le2 (certificateScaleIndex
        LocalCertificateExistence.mul_integer_log_height_zero_le2 d t) (LocalCertificateExistence.basePowerFourBound
        (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t))
      (LocalCertificateExistence.auxiliaryDegreeBound (certificateScaleIndex
          LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)))) + 1) *
      importedBlockSize (requiredDegree d (exponentR d t) LocalCertificateExistence.mul_integer_log_height_zero_le2
          (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)
          (LocalCertificateExistence.basePowerFourBound (certificateScaleIndex
          LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) (LocalCertificateExistence.auxiliaryDegreeBound
          (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t))))
  generalize requiredDegree d (exponentR d t) LocalCertificateExistence.mul_integer_log_height_zero_le2
      (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)
      (LocalCertificateExistence.basePowerFourBound (certificateScaleIndex
      LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) (LocalCertificateExistence.auxiliaryDegreeBound
      (certificateScaleIndex LocalCertificateExistence.mul_integer_log_height_zero_le2 d t)) = k
    at h1 h2 h3 h4 ⊢
  have hs := number_field_vanishing_reduction.1 k
  have hKLe : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  have hle : rectangleParameter d t ≤ importedBlockSize k := by
    refine max_le ?_ (h4.trans hKLe)
    rw [← hcard]
    calc Fintype.card (AuxVar2 (exponentR d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ importedBlockSize k := hs
  exact number_field_vanishing_reduction.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (rectangleParameter d t) (importedBlockSize k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_max_left _ _)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _))
      (Nat.succ_pos _) (le_max_right _ _) (le_trans (by omega) (hmul 2 (by norm_num))) hle)

end ArithmeticCore.TowerConstants2
