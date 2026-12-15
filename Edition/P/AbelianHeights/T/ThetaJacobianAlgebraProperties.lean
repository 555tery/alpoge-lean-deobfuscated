/- Reading edition
Defines five conditions on theta Jacobian algebras covering module finiteness,
transcendence degree, homogeneous decomposition, integrality from growth bounds, and
preservation of linear independence.
-/

module
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions
public import P.AbelianHeights.T.ThetaFrameIntegralDependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def thetaJacobianModuleFinite (g M : ℕ) : Prop :=
  ∃ s : Finset (SiegelChartAlgebra g), (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) (s : Set (SiegelChartAlgebra g))

def thetaJacobianTrdegBound (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (thetaJacobianAlgebra g M) ≤ Fintype.card (ExtendedSymmetricIndex g)

def thetaJacobianHomogeneousDecomposition (g M : ℕ) : Prop :=
  ∀ F ∈ thetaJacobianAlgebra g M, ∃ (D : ℕ) (G : ℕ → SiegelChartAlgebra g),
    (∀ d, G d ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def thetaJacobianIntegralityOfGrowth (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → SiegelChartAlgebra g) (P : SiegelChartAlgebra g),
    (∀ i, F i ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale k (F i)) → 0 < k → P ∈ thetaJacobianAlgebra g M →
    isHomogeneousInScale (k * T) P → (∃ C : ℝ, ∀ x : siegelChartOpen g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def thetaJacobianIndependenceTransfer (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → SiegelChartAlgebra g), (∀ i, F i ∈ thetaJacobianAlgebra g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) F → LinearIndependent ℂ F

def eventualThetaJacobianProperties : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    thetaJacobianModuleFinite g M ∧ thetaJacobianTrdegBound g M ∧ thetaJacobianHomogeneousDecomposition g M ∧ thetaJacobianIntegralityOfGrowth g M ∧
      thetaJacobianIndependenceTransfer g M

def thetaJacobianProperties (g M : ℕ) : Prop :=
  thetaJacobianModuleFinite g M ∧ thetaJacobianTrdegBound g M ∧ thetaJacobianHomogeneousDecomposition g M ∧ thetaJacobianIntegralityOfGrowth g M ∧
    thetaJacobianIndependenceTransfer g M

end ArithmeticCore.AbelianHeights2
