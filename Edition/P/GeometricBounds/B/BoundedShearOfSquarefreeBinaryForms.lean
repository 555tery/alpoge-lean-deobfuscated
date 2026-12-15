/- Reading edition
Constructs a bounded integral shear that represents a squarefree homogeneous binary form
by a homogenized polynomial of full degree with controlled coefficients.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

lemma succ_pow_succ_le_copy_sum (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ ResidueVector d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold ResidueVector
  exact_mod_cast h2

theorem exists_bounded_binary_form_shear : BinaryFormShearReduction := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with hpDef
  have hProj5 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG hpDef.symm
  have hpd : p.natDegree ≤ d := by
    have := binary_form_reduction_of_discr_root_formula.natDegree_dehomogenize_le3 p d
    rwa [hProj5, ← hpDef] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at hProj5
    rw [← hProj5, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := binary_form_reduction_of_discr_root_formula.exists_shift_top_ne_zero hp0 hpd
  have hfc : (binary_form_reduction_of_discr_root_formula.shiftPoly p d (t : ℤ)).coeff d ≠ 0 := by
    rw [binary_form_reduction_of_discr_root_formula.coeff_shiftPoly_top]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (binary_form_reduction_of_discr_root_formula.natDegree_shiftPoly_le p d t) hfc
  have hfNeZero2 : binary_form_reduction_of_discr_root_formula.shiftPoly p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have hSquarefree : Squarefree ((binary_form_reduction_of_discr_root_formula.shiftPoly p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [binary_form_reduction_of_discr_root_formula.map_shiftPoly]
    refine binary_form_reduction_of_discr_root_formula.squarefree_shiftPoly (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← binary_form_reduction_of_discr_root_formula.map_shiftPoly,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, hProj5]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← hProj5, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have hLBound : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ ResidueVector d * L :=
    mul_le_mul_of_nonneg_right (succ_pow_succ_le_copy_sum d) hLBound
  refine ⟨binary_form_reduction_of_discr_root_formula.shiftPoly p d t, t, htd, hfNeZero2, hfd,
    binary_form_reduction_of_discr_root_formula.discr_ne_zero_of_squarefree hSquarefree, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (binary_form_reduction_of_discr_root_formula.shiftPoly p d (t : ℤ)).support.eq_empty_or_nonempty with he | hNonzero
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) hLBound
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ hNonzero
        (fun i => ((binary_form_reduction_of_discr_root_formula.shiftPoly p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact binary_form_reduction_of_discr_root_formula.abs_coeff_shift_poly_le p d t htd L hLp k
  · intro x y
    rw [binary_form_reduction_of_discr_root_formula.homogenize_shiftPoly,
        binary_form_reduction_of_discr_root_formula.eval_shiftForm hpd, hProj5]

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
