/- Reading edition
Shows that if a family of ring maps into Witt vectors multiplies to the norm, then each
image of an element with norm prime to p has nonzero constant coefficient.
-/

module
public import P.Arithmetic.A.AuxiliaryArithmeticPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open NumberField

theorem witt_constant_coeff_of_norm_coprime_holds : WittConstantCoeffOfNormCoprime := by
  intro F _ _ d p _ σ x hProdBound hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [hProdBound x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
