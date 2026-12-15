/- Reading edition
Defines complex uniformization through a normalized exponential and specifies how a
rational torsion parametrization must agree with it and the Galois action.
-/

import P.AdditionalResults.R.RestrictionOfComplexAutomorphisms
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.T.ThetaModelsAndStableSelfDualLattices

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ}

abbrev KernelTestBounds (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) := CoordinateFamily A (e.comp (algebraMap K AlgNumbers))

abbrev conjugateMap (A : AbelianVariety3 K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) : KernelTestBounds A e →+ KernelTestBounds A e :=
  CoordinateFamily.map A (σ : ℂ →+* ℂ) (comp_embedding_eq_of_fixes h)

structure ExplicitRepresentation (A : AbelianVariety3 K) (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ KernelTestBounds A e) : Prop where
  dim : Hypotheses.dim A = g
  sg : CellAssignment Ω
  ker : j.ker ≤ standardLattice2 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice2 g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    IsNormalizedExponential t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ remaining_condition Ω a)

structure TorsionUniformization (A : AbelianVariety3 K) (X : Ab M e ε (Fin g)) (π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A) : Prop where
  le : K ≤ M
  ker : π.ker ≤ intLattice _ ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ intLattice _, π (m • l) = 0
  jet_block_map_eq_top : ∀ P, IsOfFinAddOrder P → P ∈ π.range
  is_galois_of_algebraic_alg_closed : ∀ (γ : absoluteGaloisGroup M) (σ : absoluteGaloisGroup K), σ.1 = γ.1 → ∀ a a' : RatCharSpace (Fin g), σ • π a = π a' → X.Φ γ a = a'
  hAnalytic2 : ∃ j, ExplicitRepresentation A X.Ω j ∧ ∀ a, CoordinateFamily.map A e rfl (π a) = j (withTensor a)

end diagonalEqualizer.stepFiber

end
