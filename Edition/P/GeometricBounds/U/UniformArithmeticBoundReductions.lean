/- Reading edition
Defines uniform arithmetic estimates and reduction principles linking difference heights,
root separation, rational approximation, binary form values, and superelliptic point
bounds.
-/

import P.GeometricBounds.U.UniformExplicitBoundStatements
import P.GeometricBounds.S.SuperellipticHeightReductionChain
import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

noncomputable section

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticModel

def UniformBoundsAtReciprocalSucc (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def UniformBoundTransfer (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → UniformBoundsAtReciprocalSucc P G →
    UniformBoundsAtReciprocalSucc Q G'

def ResidueVector (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def UniformScaledRootDifferenceBound (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    IsRootFactorization f α → w (q : K) ≤ absoluteDiameter w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * radical3 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def IntegerPolynomialSizeBounds2 : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ ResidueVector d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ ResidueVector d * size f) ∧
    (∀ α : Fin d → ℂ, IsRootFactorization f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ ResidueVector d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ ResidueVector d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def VandermondePairBound : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ ResidueVector d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def BinaryFormShearReduction : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ ResidueVector d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def DifferenceHeightToRootsHeight : Prop := UniformBoundTransfer UniformDifferenceHeightBound UniformRootsHeightBound
def DifferenceHeightToIntegerRadical : Prop := UniformBoundTransfer UniformDifferenceHeightBound fun d _ => UniformIntegerRadicalBound d
def RootsHeightToScaledRootDifference : Prop := UniformBoundTransfer UniformRootsHeightBound fun d _ => UniformScaledRootDifferenceBound d
def ScaledDifferenceToRootSeparation : Prop := UniformBoundTransfer (fun d _ =>
    UniformScaledRootDifferenceBound d) fun d _ => UniformRootSeparation d
def RootSeparationToMonicSeparation : Prop := UniformBoundTransfer (fun d _ => UniformRootSeparation d) fun d _ =>
    UniformMonicRootSeparation d
def RootSeparationToRationalApproximation : Prop := IntegerPolynomialSizeBounds2 → UniformBoundTransfer (fun d _ =>
    UniformRootSeparation d) fun d _ ε B => UniformRationalApproximation d ε B⁻¹
def RootSeparationToBinaryFormValues : Prop := IntegerPolynomialSizeBounds2 → VandermondePairBound →
  UniformBoundTransfer (fun d _ => UniformRootSeparation d) fun d _ ε B => 3 ≤ d → UniformBinaryFormValueBound d ε B
def BinaryFormValuesToThueBound : Prop := IntegerPolynomialSizeBounds2 → BinaryFormShearReduction →
  UniformBoundTransfer (fun d _ ε B => 3 ≤ d → UniformBinaryFormValueBound d ε B) fun d _ ε B => 3 ≤ d → BinaryFormRadicalBoundWith d ε B
def RootsHeightToSuperellipticRoots : Prop := Curves2.pairScoreBounds → Curves2.badPlaceSumBound →
  UniformBoundTransfer UniformRootsHeightBound fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → UniformSuperellipticRootBound d m r ε B
def ThueBoundToSuperellipticPoints : Prop :=
  UniformBoundTransfer (fun d _ ε B => 3 ≤ d → BinaryFormRadicalBoundWith d ε B) fun d _ ε B => 3 ≤ d →
      ∀ m, 0 < m → UniformSuperellipticPointBound d m ε B

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
