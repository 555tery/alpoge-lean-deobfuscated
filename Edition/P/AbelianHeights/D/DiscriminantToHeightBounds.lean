/- Reading edition
Derives a discriminant bound for extensions unramified outside S from a root discriminant
bound, then combines it with theta height and cover inputs to bound heights by (8g+ε)
times the base invariant.
-/

module
public import P.AbelianHeights.R.RootDiscriminantBoundAssemblyPart3
public import P.AbelianHeights.N.NormalClosureWithFactorialDegree
public import P.AbelianHeights.G.GaloisSubextensionOfAlgebraicClosure
public import P.AbelianHeights.U.UnramifiednessViaPadicEmbeddings
public import P.AbelianHeights.P.PrimeSupportLogNormBound
public import P.AbelianHeights.R.RootDiscriminantMonotonicity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem discriminant_bound_of_root_bound (h : rootDiscriminantBound) : rootDiscriminantBound2 :=
  root_discriminant_of_components exists_closure_factorial_degree isGalois_of_le_of_cond
    isUnramifiedIn_of_fixed_condition prime_support_log_norm_le log_root_discr_le_of_extension h

theorem height_bound_of_discriminant_bounds (hT : thetaHeightDiscriminantBound) (hA : thetaModelFieldControl)
    (h : rootDiscriminantBound) : thetaModelHeightBound2 :=
  main_bound_of_theta_height hT hA (discriminant_bound_of_root_bound h)

end ArithmeticCore.AbelianHeights2
