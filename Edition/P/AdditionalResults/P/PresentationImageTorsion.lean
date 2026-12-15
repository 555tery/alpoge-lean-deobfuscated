/- Reading edition
Proves that every point in the image of an abelian presentation homomorphism is torsion by
clearing denominators into the integer lattice and multiplying by the kernel exponent.
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.C.ComplexAndTorsionUniformizationData

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}

theorem exists_ne_zero_smul_map_eq_zero (h : TorsionUniformization A X π) (a) : ∃ n : ℕ, n ≠ 0 ∧ n • π a = 0 := by
  obtain ⟨m, m0, k⟩ := h.ker.2
  obtain ⟨n, n0, l⟩ := RationalLattice.exists_int_matrix_multiple a
  exact ⟨m * n, mul_ne_zero m0 n0, by rw [← map_nsmul, mul_smul, k _ l]⟩

end diagonalEqualizer.stepFiber

end
