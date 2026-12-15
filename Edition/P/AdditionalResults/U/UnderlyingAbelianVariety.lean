/- Reading edition
Defines a conversion retaining the underlying scheme, group structure, properness and
geometric integrality of an abelian variety carrying additional data.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

open AbelianVarietyArithmetic Hypotheses Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev model5 (A : AbelianVarietyGalois.AbelianVariety3 K) : AbelianVariety3 K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : AbelianVarietyGalois.AbelianVariety3 K} {l r : ℕ} [Fact l.Prime]
end diagonalEqualizer.stepFiber

end
