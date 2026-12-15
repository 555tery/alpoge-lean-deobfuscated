/- Reading edition
Proves that affine space with finitely many coordinates over a field is a Jacobson space
and supplies the corresponding instance.
-/

import Mathlib

universe u

open AlgebraicGeometry

namespace SchemeGeometry

theorem affineSpace_jacobsonSpace (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  JacobsonSpace.of_isClosedEmbedding
    (Scheme.homeoOfIso (AffineSpace.SpecIso n (CommRingCat.of k))).isClosedEmbedding

instance instAffineSpaceJacobsonSpace (k : Type u) [Field k] (n : Type u) [Finite n] :
    JacobsonSpace (AffineSpace n (Spec (CommRingCat.of k))) :=
  affineSpace_jacobsonSpace k n

end SchemeGeometry
