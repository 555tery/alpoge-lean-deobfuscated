/- Reading edition
Combines the sharp and uniform transfers from atlas inequalities to height bounds using
geometric inputs, place estimates and a small point bound.
-/

module
public import P.Arithmetic.S.SharpAtlasHeightTransfer
public import P.Arithmetic.U.UniformAtlasHeightTransfer

@[expose] public section

namespace ArithmeticCore.Complete2

theorem height_bounds_of_atlas_inequalities : AtlasMainInequalityReduction :=
    fun hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2 hHeight6 hWeil hBase8 _ hIteratedEstimate _ ↦
  ⟨AtlasMainInequalityReduction.sharp_height_bound_of_atlas hL hApprox hGrowth3 hDual3 hLinearSolution formHeight2
      hHeight6 hWeil hBase8 hIteratedEstimate,
    AtlasMainInequalityReduction.uniform_height_bound_of_atlas hL hApprox hGrowth3 hDual3 hLinearSolution
        formHeight2 hHeight6 hWeil hBase8 hIteratedEstimate⟩

end ArithmeticCore.Complete2
