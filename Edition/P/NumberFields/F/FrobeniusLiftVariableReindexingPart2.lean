/- Reading edition
Shows that reindexing preserves zeroth Witt coordinates and therefore commutes with the
Frobenius lift of each polynomial variable.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace Frobenius2

theorem reindex_witt_variable_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    reindexWittCoordinates K n f ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (wittVariables p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end Frobenius2

theorem reindex_frobenius_lift_X : FrobeniusLiftReindexing := by
  intro p _ K _ ι ι' n f l
  rw [wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, Frobenius2.reindex_witt_variable_coeff_zero]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
