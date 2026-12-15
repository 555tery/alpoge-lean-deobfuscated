/- Reading edition
Defines derivative stability and exact weight extraction for root constraints, together
with a reduction from auxiliary existence and derivative ideal certificates to bounded
root polynomials.
-/

module
public import P.Arithmetic.W.WittAuxiliaryGrowthParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def RootConstraintDerivativeStability : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))),
    P ∈ rootConstraintSpace p K m θ r l T s → 2 * (m + 1) * indexWeight p 1 I ≤ T → D p K I P ∈ rootConstraintSpace p K m θ r l T (s + 1)

def ExactWeightRootComponentExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))), P ∈ rootConstraintSpace p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : CoordPolynomial K (constantDepth 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ rootConstraintSpace p K m θ r l T s ∧ P₁ ∈ exactWeight p _ K 1 γ

def RootAuxiliaryFromConstraintsAndElimination : Prop :=
  ∀ q s m l κ : ℕ, NonzeroRootConstraintExists q s m l → BoundedDerivativeIdealCertificate m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    rootAuxiliaryPolynomialExists q (s + 1) l m κ

end ArithmeticCore.Gadget.LocalCertificateExistence
