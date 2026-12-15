/- Reading edition
Combines an upper estimate, a radical-membership height bound and a divisibility input to
give a local bound on the j-invariant together with discriminant divisibility.
-/

module
public import P.Arithmetic.T.TorsionFieldAndDivisibilityStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults

theorem local_j_bound_and_discriminant_div (hUpperEstimate : JPoleOrderDivisibleByP) (hMemRadical : LogRadicalHeightBound)
    (hCompPrime : CartanImageDeltaThreeDivisible) : LocalJBoundAndDiscriminantDivisibility :=
  fun F _ _ W p hΔ hp hp20 hN =>
    ⟨hMemRadical F (jInv2 W) p hp (hUpperEstimate F W p hΔ hp hp20 hN), hCompPrime F W p hΔ hp hp20 hN⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
