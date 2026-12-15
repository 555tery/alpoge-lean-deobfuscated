/- Reading edition
Assembles the ideal atlas inequality transfer from the pair transfer and height sum
hypotheses.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalityAssembly

@[expose] public section

namespace ArithmeticCore.Complete2
open ArithmeticCore.V.Vojta

theorem ideal_atlas_inequality_transfer : AtlasInequalityTransfer := by
  intro hPL hHeightSum hCastEq hFE hCF G G' hL hS hG3 hBC hCAux2 hNormLe7 hUAux4 hEntropyB
  exact ⟨fun hFAux => AtlasInequalityTransfer.atlas_height_inequality_of_pair_sum hPL hHeightSum hCastEq hFE
      hCF hL.1 hS hG3 hBC hCAux2 hNormLe7 hUAux4 hEntropyB hFAux
      (fun g d => (AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).1) (fun g d L hLBound =>
          (AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).2 L hLBound),
    fun hFAux => AtlasInequalityTransfer.atlas_height_inequality_of_pair_sum hPL hHeightSum hCastEq hFE hCF
        hL.1 hS hG3 hBC hCAux2 hNormLe7 hUAux4 hEntropyB hFAux
      (fun g d => (AtlasInequalityTransfer.growth_lift_bounds hL g d).1) (fun g d L hLBound =>
          (AtlasInequalityTransfer.growth_lift_bounds hL g d).2 L hLBound)⟩

end ArithmeticCore.Complete2
